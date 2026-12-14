/-
  Theorem 26: Floyd–Warshall All-Pairs Shortest Paths
  (Roy 1959, Floyd 1962, Warshall 1962)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `fwDist_exact_under`: Under `NoNegCycle G`, for every `k ≤ n` and `u, v : Fin n`,
     `fwDist G k u v` is the exact minimum weight over all directed walks from `u` to `v`
     whose strictly intermediate vertices all have index `< k` (and `none` iff no such walk exists).
  2. `floyd_warshall_apsp`: Under `NoNegCycle G`, `fwDist G n u v` equals the exact
     all-pairs shortest-walk distance from `u` to `v` over all directed walks of any length.
  3. `floyd_warshall_neg_cycle_detection`: If any diagonal entry `fwDist G n u u` is strictly
     negative, then `G` contains a negative-weight directed cycle.
  4. `floyd_warshall_triangle`: Under `NoNegCycle G`, the all-pairs shortest-path table
     satisfies the triangle inequality `d(u, v) ≤ d(u, x) + d(x, v)`.
-/

namespace Algorithms.FloydWarshall

/-- A weighted directed graph on vertex set `Fin n` with integer edge weights. -/
structure WDiGraph (n : Nat) where
  weight : Fin n → Fin n → Option Int

/-- Directed walk from `u` to `v` of total weight `d` whose strictly intermediate
    vertices all have index `< k`. -/
inductive WalkUnder {n : Nat} (G : WDiGraph n) (k : Nat) : Fin n → Fin n → Int → Prop where
  | nil (u : Fin n) : WalkUnder G k u u 0
  | edge {u v : Fin n} {w : Int} : G.weight u v = some w → WalkUnder G k u v w
  | cons {u x v : Fin n} {w d : Int} :
      G.weight u x = some w → x.val < k → WalkUnder G k x v d → WalkUnder G k u v (w + d)

/-- Unrestricted directed walk from `u` to `v` of total weight `d`. -/
inductive Walk {n : Nat} (G : WDiGraph n) : Fin n → Fin n → Int → Prop where
  | nil (u : Fin n) : Walk G u u 0
  | cons {u x v : Fin n} {w d : Int} :
      G.weight u x = some w → Walk G x v d → Walk G u v (w + d)

/-- No negative-weight directed cycle exists in `G`. -/
def NoNegCycle {n : Nat} (G : WDiGraph n) : Prop :=
  ∀ (x : Fin n) (d : Int), Walk G x x d → 0 ≤ d

/-- Ordering on `Option Int` where `none` represents `+∞`. -/
def leOpt : Option Int → Option Int → Prop
  | some a, some b => a ≤ b
  | some _, none => True
  | none, some _ => False
  | none, none => True

/-- Strict ordering on `Option Int` where `none` represents `+∞`. -/
def ltOpt : Option Int → Option Int → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, _ => False

/-- Minimum of two `Option Int` values (`none` is `+∞`). -/
def minOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => if a ≤ b then some a else some b

/-- Addition of two `Option Int` distances (`none` is `+∞`). -/
def addOpt2 : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

/-- Floyd–Warshall DP table: `fwDist G k u v` is the shortest-walk distance from `u` to `v`
    allowing only intermediate vertices with index `< k`. -/
def fwDist {n : Nat} (G : WDiGraph n) : Nat → Fin n → Fin n → Option Int
  | 0, u, v =>
    if u = v then minOpt (some 0) (G.weight u v) else G.weight u v
  | k + 1, u, v =>
    if hk : k < n then
      let kv : Fin n := ⟨k, hk⟩
      minOpt (fwDist G k u v) (addOpt2 (fwDist G k u kv) (fwDist G k kv v))
    else
      fwDist G k u v

/-! ### Helper lemmas on `Option Int` arithmetic -/

theorem leOpt_refl (x : Option Int) : leOpt x x := by
  cases x <;> simp [leOpt]

theorem leOpt_trans {x y z : Option Int} (h1 : leOpt x y) (h2 : leOpt y z) : leOpt x z := by
  cases x <;> cases y <;> cases z <;> simp [leOpt] at h1 h2 ⊢
  omega

theorem minOpt_le_left (a b : Option Int) : leOpt (minOpt a b) a := by
  cases a with
  | none => cases b <;> simp [minOpt, leOpt]
  | some a =>
    cases b with
    | none => simp [minOpt, leOpt]
    | some b =>
      by_cases h : a ≤ b
      · simp [minOpt, leOpt, h]
      · simp only [minOpt, h, ↓reduceIte, leOpt]; omega

theorem minOpt_le_right (a b : Option Int) : leOpt (minOpt a b) b := by
  cases a with
  | none => cases b <;> simp [minOpt, leOpt]
  | some a =>
    cases b with
    | none => simp [minOpt, leOpt]
    | some b =>
      by_cases h : a ≤ b
      · simp [minOpt, leOpt, h]
      · simp [minOpt, leOpt, h]

theorem minOpt_eq_some_cases {a b : Option Int} {d : Int} (h : minOpt a b = some d) :
    a = some d ∨ b = some d := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      by_cases hxy : x ≤ y
      · simp [minOpt, hxy] at h; exact Or.inl (by rw [h])
      · simp [minOpt, hxy] at h; exact Or.inr (by rw [h])

theorem addOpt2_mono {a1 a2 b1 b2 : Option Int}
    (ha : leOpt a1 a2) (hb : leOpt b1 b2) : leOpt (addOpt2 a1 b1) (addOpt2 a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [leOpt, addOpt2] at ha hb ⊢
  omega

/-! ### Structural lemmas on `WalkUnder` and `Walk` -/

theorem WalkUnder.mono {n : Nat} {G : WDiGraph n} {k1 k2 : Nat} {u v : Fin n} {d : Int}
    (hk : k1 ≤ k2) (h : WalkUnder G k1 u v d) : WalkUnder G k2 u v d := by
  induction h with
  | nil u => exact WalkUnder.nil u
  | edge hw => exact WalkUnder.edge hw
  | cons hw hx _ ih => exact WalkUnder.cons hw (Nat.lt_of_lt_of_le hx hk) ih

theorem WalkUnder.toWalk {n : Nat} {G : WDiGraph n} {k : Nat} {u v : Fin n} {d : Int}
    (h : WalkUnder G k u v d) : Walk G u v d := by
  induction h with
  | nil u => exact Walk.nil u
  | edge hw =>
    have h1 := Walk.cons hw (Walk.nil _)
    rwa [Int.add_zero] at h1
  | cons hw _ _ ih => exact Walk.cons hw ih

theorem Walk.toWalkUnder {n : Nat} {G : WDiGraph n} {u v : Fin n} {d : Int}
    (h : Walk G u v d) : WalkUnder G n u v d := by
  induction h with
  | nil u => exact WalkUnder.nil u
  | @cons u x v w d hw _ ih =>
    exact WalkUnder.cons hw x.isLt ih

theorem walkUnder_n_iff_walk {n : Nat} (G : WDiGraph n) (u v : Fin n) (d : Int) :
    WalkUnder G n u v d ↔ Walk G u v d :=
  ⟨WalkUnder.toWalk, Walk.toWalkUnder⟩

theorem Walk.append {n : Nat} {G : WDiGraph n} {u x v : Fin n} {d1 d2 : Int}
    (h1 : Walk G u x d1) (h2 : Walk G x v d2) : Walk G u v (d1 + d2) := by
  induction h1 with
  | nil _ => simpa [Int.zero_add] using h2
  | cons hw _ ih =>
    rw [Int.add_assoc]
    exact Walk.cons hw (ih h2)

theorem WalkUnder.append_via {n : Nat} {G : WDiGraph n} {k : Nat} {u x v : Fin n} {d1 d2 : Int}
    (hx : x.val < k + 1) (h1 : WalkUnder G k u x d1) (h2 : WalkUnder G k x v d2) :
    WalkUnder G (k + 1) u v (d1 + d2) := by
  induction h1 with
  | nil _ =>
    rw [Int.zero_add]
    exact h2.mono (Nat.le_succ k)
  | edge hw =>
    exact WalkUnder.cons hw hx (h2.mono (Nat.le_succ k))
  | cons hw hy _ ih =>
    rw [Int.add_assoc]
    exact WalkUnder.cons hw (Nat.lt_succ_of_lt hy) (ih hx h2)

/-! ### Key decomposition lemma for `WalkUnder G (k + 1)` -/

theorem walkUnder_succ_decompose {n : Nat} {G : WDiGraph n}
    (hnc : NoNegCycle G) {k : Nat} (hk : k < n) {u v : Fin n} {d : Int}
    (h : WalkUnder G (k + 1) u v d) :
    (∃ d', d' ≤ d ∧ WalkUnder G k u v d') ∨
    (∃ d1 d2, d1 + d2 ≤ d ∧ WalkUnder G k u ⟨k, hk⟩ d1 ∧ WalkUnder G k ⟨k, hk⟩ v d2) := by
  induction h with
  | nil u =>
    exact Or.inl ⟨0, Int.le_refl 0, WalkUnder.nil u⟩
  | edge hw =>
    exact Or.inl ⟨_, Int.le_refl _, WalkUnder.edge hw⟩
  | @cons u x v w d_xv hw hx_lt _ ih =>
    rcases ih with ⟨d', hd', h_xv⟩ | ⟨d1, d2, hd12, h_xkv, h_kvv⟩
    · by_cases hxk : x.val < k
      · exact Or.inl ⟨w + d', by omega, WalkUnder.cons hw hxk h_xv⟩
      · have hxeq : x = ⟨k, hk⟩ := Fin.ext (show x.val = k by omega)
        subst hxeq
        exact Or.inr ⟨w, d', by omega, WalkUnder.edge hw, h_xv⟩
    · by_cases hxk : x.val < k
      · exact Or.inr ⟨w + d1, d2, by omega, WalkUnder.cons hw hxk h_xkv, h_kvv⟩
      · have hxeq : x = ⟨k, hk⟩ := Fin.ext (show x.val = k by omega)
        subst hxeq
        have hcycle : 0 ≤ d1 := hnc ⟨k, hk⟩ d1 h_xkv.toWalk
        exact Or.inr ⟨w, d2, by omega, WalkUnder.edge hw, h_kvv⟩

/-! ### Soundness and optimality of `fwDist` -/

/-- Every finite value computed by `fwDist G k u v` is realized by a `WalkUnder G k u v d`. -/
theorem fwDist_sound {n : Nat} (G : WDiGraph n) (k : Nat) (u v : Fin n) (d : Int)
    (h : fwDist G k u v = some d) : WalkUnder G k u v d := by
  induction k generalizing u v d with
  | zero =>
    unfold fwDist at h
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte] at h
      rcases minOpt_eq_some_cases h with h0 | hw
      · injection h0 with h0
        subst h0
        exact WalkUnder.nil u
      · exact WalkUnder.edge hw
    · simp only [huv, ↓reduceIte] at h
      exact WalkUnder.edge h
  | succ k ih =>
    unfold fwDist at h
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte] at h
      rcases minOpt_eq_some_cases h with hleft | hright
      · exact (ih u v d hleft).mono (Nat.le_succ k)
      · cases h1 : fwDist G k u ⟨k, hk⟩ with
        | none => simp [h1, addOpt2] at hright
        | some d1 =>
          cases h2 : fwDist G k ⟨k, hk⟩ v with
          | none => simp [h1, h2, addOpt2] at hright
          | some d2 =>
            simp [h1, h2, addOpt2] at hright
            subst hright
            exact WalkUnder.append_via (Nat.lt_succ_self k) (ih u ⟨k, hk⟩ d1 h1) (ih ⟨k, hk⟩ v d2 h2)
    · simp only [hk, ↓reduceDIte] at h
      exact (ih u v d h).mono (Nat.le_succ k)

/-- Under `NoNegCycle G`, `fwDist G k u v` is a lower bound on all `WalkUnder G k u v d`
    for every `k ≤ n`. -/
theorem fwDist_le_walkUnder {n : Nat} {G : WDiGraph n} (hnc : NoNegCycle G)
    (k : Nat) (hk_le : k ≤ n) (u v : Fin n) (d : Int) (hw : WalkUnder G k u v d) :
    leOpt (fwDist G k u v) (some d) := by
  induction k generalizing u v d with
  | zero =>
    cases hw with
    | nil u =>
      simp only [fwDist, ↓reduceIte]
      exact minOpt_le_left (some 0) (G.weight u u)
    | edge hwt =>
      unfold fwDist
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, hwt]
        exact minOpt_le_right (some 0) (some d)
      · simp only [huv, ↓reduceIte, hwt]
        exact leOpt_refl (some d)
    | cons _ hx _ =>
      omega
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le hk_le
    have hkle : k ≤ n := Nat.le_of_lt hk
    unfold fwDist
    simp only [hk, ↓reduceDIte]
    rcases walkUnder_succ_decompose hnc hk hw with ⟨d', hd', h_uv⟩ | ⟨d1, d2, hd12, h_ukv, h_kvv⟩
    · have hih := ih hkle u v d' h_uv
      have h1 : leOpt (fwDist G k u v) (some d) := leOpt_trans hih hd'
      exact leOpt_trans (minOpt_le_left _ _) h1
    · have hih1 := ih hkle u ⟨k, hk⟩ d1 h_ukv
      have hih2 := ih hkle ⟨k, hk⟩ v d2 h_kvv
      have hadd := addOpt2_mono hih1 hih2
      have h2 : leOpt (addOpt2 (fwDist G k u ⟨k, hk⟩) (fwDist G k ⟨k, hk⟩ v)) (some d) :=
        leOpt_trans hadd (by simp only [addOpt2, leOpt]; exact hd12)
      exact leOpt_trans (minOpt_le_right _ _) h2

/-! ### Main Theorems -/

/-- **Theorem 1 (k-Intermediate-Vertex Invariant):**
    Under `NoNegCycle G`, for every `k ≤ n` and `u, v : Fin n`:
    - `fwDist G k u v = some d` iff `d` is the exact minimum weight over all `WalkUnder G k u v`;
    - `fwDist G k u v = none` iff no `WalkUnder G k u v` exists. -/
theorem fwDist_exact_under {n : Nat} {G : WDiGraph n} (hnc : NoNegCycle G)
    (k : Nat) (hk : k ≤ n) (u v : Fin n) :
    (∀ d : Int, fwDist G k u v = some d ↔
      (WalkUnder G k u v d ∧ ∀ d', WalkUnder G k u v d' → d ≤ d')) ∧
    (fwDist G k u v = none ↔ ∀ d, ¬ WalkUnder G k u v d) := by
  constructor
  · intro d
    constructor
    · intro hfw
      refine ⟨fwDist_sound G k u v d hfw, ?_⟩
      intro d' hw'
      have hle := fwDist_le_walkUnder hnc k hk u v d' hw'
      rw [hfw] at hle
      exact hle
    · rintro ⟨hw, hmin⟩
      have hle := fwDist_le_walkUnder hnc k hk u v d hw
      cases hfw : fwDist G k u v with
      | none => rw [hfw] at hle; exact False.elim hle
      | some d0 =>
        rw [hfw] at hle
        have hd0 : d ≤ d0 := hmin d0 (fwDist_sound G k u v d0 hfw)
        have heq : d0 = d := Int.le_antisymm hle hd0
        rw [heq]
  · constructor
    · intro hnone d hw
      have hle := fwDist_le_walkUnder hnc k hk u v d hw
      rw [hnone] at hle
      exact hle
    · intro hno
      cases hfw : fwDist G k u v with
      | none => rfl
      | some d => exact False.elim (hno d (fwDist_sound G k u v d hfw))

/-- **Theorem 2 (Floyd–Warshall All-Pairs Shortest Paths):**
    Under `NoNegCycle G`, `fwDist G n u v` equals the exact shortest-walk weight from `u` to `v`
    over all directed walks of arbitrary length (and `none` iff `v` is unreachable from `u`). -/
theorem floyd_warshall_apsp {n : Nat} {G : WDiGraph n} (hnc : NoNegCycle G)
    (u v : Fin n) :
    (∀ d : Int, fwDist G n u v = some d ↔
      (Walk G u v d ∧ ∀ d', Walk G u v d' → d ≤ d')) ∧
    (fwDist G n u v = none ↔ ∀ d, ¬ Walk G u v d) := by
  have ⟨h1, h2⟩ := fwDist_exact_under hnc n (Nat.le_refl n) u v
  constructor
  · intro d
    rw [h1 d]
    constructor
    · rintro ⟨hw, hmin⟩
      exact ⟨hw.toWalk, fun d' hw' => hmin d' hw'.toWalkUnder⟩
    · rintro ⟨hw, hmin⟩
      exact ⟨hw.toWalkUnder, fun d' hw' => hmin d' hw'.toWalk⟩
  · rw [h2]
    constructor
    · intro h d hw; exact h d hw.toWalkUnder
    · intro h d hw; exact h d hw.toWalk

/-- **Theorem 3 (Negative-Cycle Detection):**
    If any diagonal entry `fwDist G n u u` is strictly negative, then `G` contains a
    negative-weight directed cycle. -/
theorem floyd_warshall_neg_cycle_detection {n : Nat} {G : WDiGraph n} {u : Fin n}
    (h : ltOpt (fwDist G n u u) (some 0)) : ¬ NoNegCycle G := by
  intro hnc
  cases hfw : fwDist G n u u with
  | none => rw [hfw] at h; exact h
  | some d =>
    rw [hfw] at h
    have hw : Walk G u u d := (fwDist_sound G n u u d hfw).toWalk
    have h0 : 0 ≤ d := hnc u d hw
    simp [ltOpt] at h
    omega

/-- **Theorem 4 (All-Pairs Triangle Inequality):**
    Under `NoNegCycle G`, `fwDist G n u v ≤ fwDist G n u x + fwDist G n x v`
    for all vertices `u, x, v : Fin n`. -/
theorem floyd_warshall_triangle {n : Nat} {G : WDiGraph n} (hnc : NoNegCycle G)
    (u x v : Fin n) :
    leOpt (fwDist G n u v) (addOpt2 (fwDist G n u x) (fwDist G n x v)) := by
  cases h1 : fwDist G n u x with
  | none =>
    simp only [addOpt2]
    cases fwDist G n u v <;> simp [leOpt]
  | some d1 =>
    cases h2 : fwDist G n x v with
    | none =>
      simp only [addOpt2]
      cases fwDist G n u v <;> simp [leOpt]
    | some d2 =>
      simp only [addOpt2]
      have w1 : Walk G u x d1 := (fwDist_sound G n u x d1 h1).toWalk
      have w2 : Walk G x v d2 := (fwDist_sound G n x v d2 h2).toWalk
      exact fwDist_le_walkUnder hnc n (Nat.le_refl n) u v (d1 + d2) (w1.append w2).toWalkUnder

end Algorithms.FloydWarshall

#print axioms Algorithms.FloydWarshall.fwDist_exact_under
#print axioms Algorithms.FloydWarshall.floyd_warshall_apsp
#print axioms Algorithms.FloydWarshall.floyd_warshall_neg_cycle_detection
#print axioms Algorithms.FloydWarshall.floyd_warshall_triangle
