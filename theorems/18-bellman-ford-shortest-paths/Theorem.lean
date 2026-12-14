/-
  Theorem 18: Bellman–Ford Algorithm — Shortest Paths & Negative-Cycle Detection
  (Bellman 1958, Ford 1956)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `bfDist_exact_at_most_k`: After `k` relaxation rounds, `bfDist G s k v` equals the exact
     minimum weight over all directed walks from `s` to `v` using at most `k` edges.
  2. `walk_decompose_cycle`: Any walk of length `k ≥ n` on `n` vertices contains a repeated
     vertex and decomposes into a prefix, a non-empty cycle, and a suffix.
  3. `bellman_ford_no_neg_cycle`: If `n > 0` and no negative-weight cycle is reachable from `s`,
     then `bfDist G s (n - 1) v` gives the exact shortest-walk weight over ALL walks of any
     length, and the `n`-th round makes no improvement (`bfDist G s n v = bfDist G s (n - 1) v`).
  4. `bellman_ford_neg_cycle_detection`: If `n > 0` and the `n`-th round strictly improves some
     vertex's distance, then there exists a negative-weight cycle reachable from `s`.
-/

namespace Algorithms.BellmanFord

/-- A weighted directed graph on vertex set `Fin n` with integer edge weights. -/
structure IntWDiGraph (n : Nat) where
  weight : Fin n → Fin n → Option Int

/-- Explicit directed walk from `u` to `v` of edge-length `k` and total weight `d`. -/
inductive WalkData {n : Nat} (G : IntWDiGraph n) : Fin n → Fin n → Nat → Int → Type where
  | nil (u : Fin n) : WalkData G u u 0 0
  | snoc {u v x : Fin n} {k : Nat} {d wt : Int} :
      WalkData G u v k d → G.weight v x = some wt → WalkData G u x (k + 1) (d + wt)

/-- Propositional existence of a walk from `u` to `v` of edge-length `k` and total weight `d`. -/
def Walk {n : Nat} (G : IntWDiGraph n) (u v : Fin n) (k : Nat) (d : Int) : Prop :=
  Nonempty (WalkData G u v k d)

/-- No negative-weight directed cycle is reachable from `s`. -/
def NoNegCycleReachable {n : Nat} (G : IntWDiGraph n) (s : Fin n) : Prop :=
  ∀ (x : Fin n) (k1 k2 : Nat) (d1 d2 : Int),
    0 < k2 → Walk G s x k1 d1 → Walk G x x k2 d2 → 0 ≤ d2

/-- There exists a negative-weight directed cycle reachable from `s`. -/
def HasNegCycleReachable {n : Nat} (G : IntWDiGraph n) (s : Fin n) : Prop :=
  ∃ (x : Fin n) (k1 k2 : Nat) (d1 d2 : Int),
    0 < k2 ∧ Walk G s x k1 d1 ∧ Walk G x x k2 d2 ∧ d2 < 0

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

/-- Add a finite edge weight to an `Option Int` distance. -/
def addOpt : Option Int → Int → Option Int
  | none, _ => none
  | some d, w => some (d + w)

theorem leOpt_refl (x : Option Int) : leOpt x x := by
  cases x <;> simp [leOpt]

theorem leOpt_antisymm {x y : Option Int} (h1 : leOpt x y) (h2 : leOpt y x) : x = y := by
  cases x <;> cases y <;> simp [leOpt] at h1 h2 ⊢
  omega

theorem ltOpt_irrefl (x : Option Int) : ¬ ltOpt x x := by
  cases x <;> simp [ltOpt]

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

theorem minOpt_some_iff {a b : Option Int} {d : Int} :
    minOpt a b = some d → a = some d ∨ b = some d := by
  cases a with
  | none => intro h; exact Or.inr h
  | some a =>
    cases b with
    | none => intro h; exact Or.inl h
    | some b =>
      intro h
      by_cases hle : a ≤ b
      · simp only [minOpt, hle, ↓reduceIte] at h; exact Or.inl h
      · simp only [minOpt, hle, ↓reduceIte] at h; exact Or.inr h

/-! ### Bellman–Ford `k`-Round Relaxation -/

/-- Relax all incoming edges `u → v` with `u.val < m` against `dist`. -/
def relaxIncomingBelow {n : Nat} (G : IntWDiGraph n) (dist : Fin n → Option Int)
    (v : Fin n) : (m : Nat) → m ≤ n → Option Int
  | 0, _ => dist v
  | m + 1, hm =>
    match G.weight ⟨m, hm⟩ v with
    | none => relaxIncomingBelow G dist v m (Nat.le_of_succ_le hm)
    | some w => minOpt (relaxIncomingBelow G dist v m (Nat.le_of_succ_le hm)) (addOpt (dist ⟨m, hm⟩) w)

/-- One Bellman–Ford relaxation round for vertex `v`. -/
def relaxVertex {n : Nat} (G : IntWDiGraph n) (dist : Fin n → Option Int) (v : Fin n) : Option Int :=
  relaxIncomingBelow G dist v n (Nat.le_refl n)

/-- `bfDist G s k v`: Bellman–Ford distance estimate after `k` relaxation rounds. -/
def bfDist {n : Nat} (G : IntWDiGraph n) (s : Fin n) : Nat → Fin n → Option Int
  | 0, v => if v = s then some 0 else none
  | k + 1, v => relaxVertex G (bfDist G s k) v

/-! ### Specification of `relaxIncomingBelow` and Round-`k` Exactness -/

private theorem leOpt_trans {x y z : Option Int} (h1 : leOpt x y) (h2 : leOpt y z) : leOpt x z := by
  cases x <;> cases y <;> cases z <;> simp [leOpt] at h1 h2 ⊢
  omega

private theorem relaxIncomingBelow_le_init {n : Nat} (G : IntWDiGraph n)
    (dist : Fin n → Option Int) (v : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n), leOpt (relaxIncomingBelow G dist v m hm) (dist v)
  | 0, _ => leOpt_refl _
  | m + 1, hm => by
    unfold relaxIncomingBelow
    have ih := relaxIncomingBelow_le_init G dist v m (Nat.le_of_succ_le hm)
    cases G.weight ⟨m, hm⟩ v with
    | none => exact ih
    | some w => exact leOpt_trans (minOpt_le_left _ _) ih

private theorem relaxIncomingBelow_le_edge {n : Nat} (G : IntWDiGraph n)
    (dist : Fin n → Option Int) (v : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n) (u : Fin n) (w : Int),
      u.val < m → G.weight u v = some w →
      leOpt (relaxIncomingBelow G dist v m hm) (addOpt (dist u) w)
  | 0, _, u, _, hu, _ => absurd hu (Nat.not_lt_zero u.val)
  | m + 1, hm, u, w, hu, hwt => by
    unfold relaxIncomingBelow
    by_cases heq : u.val = m
    · have hueq : u = ⟨m, hm⟩ := Fin.ext heq
      rw [← hueq, hwt]
      exact minOpt_le_right _ _
    · have ih := relaxIncomingBelow_le_edge G dist v m (Nat.le_of_succ_le hm) u w (by omega) hwt
      cases G.weight ⟨m, hm⟩ v with
      | none => exact ih
      | some w' => exact leOpt_trans (minOpt_le_left _ _) ih

private theorem relaxIncomingBelow_some_witness {n : Nat} (G : IntWDiGraph n)
    (dist : Fin n → Option Int) (v : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Int),
      relaxIncomingBelow G dist v m hm = some d →
      dist v = some d ∨
      ∃ (u : Fin n) (du w : Int), dist u = some du ∧ G.weight u v = some w ∧ du + w = d
  | 0, _, _, h => Or.inl h
  | m + 1, hm, d, h => by
    unfold relaxIncomingBelow at h
    cases hwt : G.weight ⟨m, hm⟩ v with
    | none =>
      rw [hwt] at h
      exact relaxIncomingBelow_some_witness G dist v m (Nat.le_of_succ_le hm) d h
    | some w =>
      rw [hwt] at h
      rcases minOpt_some_iff h with hleft | hright
      · exact relaxIncomingBelow_some_witness G dist v m (Nat.le_of_succ_le hm) d hleft
      · cases hdu : dist ⟨m, hm⟩ with
        | none => rw [hdu] at hright; nomatch hright
        | some du =>
          rw [hdu] at hright
          simp only [addOpt] at hright
          injection hright with heq
          exact Or.inr ⟨⟨m, hm⟩, du, w, hdu, hwt, heq⟩

/-- Soundness of `bfDist`: any finite `bfDist G s k v = some d` is realized by a walk of
    at most `k` edges. -/
theorem bfDist_sound {n : Nat} (G : IntWDiGraph n) (s : Fin n) :
    ∀ (k : Nat) (v : Fin n) (d : Int),
      bfDist G s k v = some d → ∃ m : Nat, m ≤ k ∧ Walk G s v m d
  | 0, v, d, h => by
    simp only [bfDist] at h
    split at h
    · rename_i heq
      subst heq
      injection h with hd
      subst hd
      exact ⟨0, Nat.le_refl 0, ⟨WalkData.nil v⟩⟩
    · nomatch h
  | k + 1, v, d, h => by
    unfold bfDist relaxVertex at h
    rcases relaxIncomingBelow_some_witness G (bfDist G s k) v n (Nat.le_refl n) d h with
      hprev | ⟨u, du, w, hdu, hwt, heq⟩
    · rcases bfDist_sound G s k v d hprev with ⟨m, hm, hw⟩
      exact ⟨m, Nat.le_succ_of_le hm, hw⟩
    · rcases bfDist_sound G s k u du hdu with ⟨m, hm, ⟨p⟩⟩
      subst heq
      exact ⟨m + 1, Nat.succ_le_succ hm, ⟨WalkData.snoc p hwt⟩⟩

/-- Optimality of `bfDist` up to `k` edges: every walk from `s` to `v` of length `m ≤ k`
    has weight at least `bfDist G s k v`. -/
theorem bfDist_le_walk {n : Nat} (G : IntWDiGraph n) (s : Fin n) :
    ∀ (k : Nat) (v : Fin n) (m : Nat) (d : Int),
      m ≤ k → Walk G s v m d → leOpt (bfDist G s k v) (some d)
  | 0, v, m, d, hm, ⟨p⟩ => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    cases p with
    | nil => simp [bfDist, leOpt]
  | k + 1, v, m, d, hm, ⟨p⟩ => by
    cases p with
    | nil =>
      have hprev := bfDist_le_walk G s k s 0 0 (Nat.zero_le k) ⟨WalkData.nil s⟩
      have hstep := relaxIncomingBelow_le_init G (bfDist G s k) s n (Nat.le_refl n)
      cases h1 : bfDist G s k s with
      | none => rw [h1] at hprev; exact False.elim hprev
      | some a =>
        rw [h1] at hprev hstep
        cases h2 : relaxIncomingBelow G (bfDist G s k) s n (Nat.le_refl n) with
        | none => rw [h2] at hstep; exact False.elim hstep
        | some b =>
          rw [h2] at hstep
          simp only [bfDist, relaxVertex, h2, leOpt] at hprev hstep ⊢
          omega
    | snoc p' hwt =>
      rename_i u m' d' wt
      have hprev := bfDist_le_walk G s k u m' d' (Nat.le_of_succ_le_succ hm) ⟨p'⟩
      have hstep := relaxIncomingBelow_le_edge G (bfDist G s k) v n (Nat.le_refl n) u wt u.isLt hwt
      cases h1 : bfDist G s k u with
      | none => rw [h1] at hprev; exact False.elim hprev
      | some a =>
        rw [h1] at hprev hstep
        simp only [addOpt] at hstep
        cases h2 : relaxIncomingBelow G (bfDist G s k) v n (Nat.le_refl n) with
        | none => rw [h2] at hstep; exact False.elim hstep
        | some b =>
          rw [h2] at hstep
          simp only [bfDist, relaxVertex, h2, leOpt] at hprev hstep ⊢
          omega

/-- Theorem 1 (Round-`k` Exactness): After `k` rounds, `bfDist G s k v` is the exact
    minimum weight over all walks from `s` to `v` of at most `k` edges. -/
theorem bfDist_exact_at_most_k {n : Nat} (G : IntWDiGraph n) (s v : Fin n) (k : Nat) :
    (∀ d : Int, bfDist G s k v = some d ↔
      (∃ m : Nat, m ≤ k ∧ Walk G s v m d) ∧
      (∀ (m : Nat) (d' : Int), m ≤ k → Walk G s v m d' → d ≤ d')) ∧
    (bfDist G s k v = none ↔ ∀ (m : Nat) (d : Int), m ≤ k → ¬ Walk G s v m d) := by
  refine ⟨?_, ?_⟩
  · intro d
    constructor
    · intro h
      refine ⟨bfDist_sound G s k v d h, ?_⟩
      intro m d' hm hw
      have hle := bfDist_le_walk G s k v m d' hm hw
      rw [h] at hle
      exact hle
    · rintro ⟨⟨m, hm, hw⟩, hmin⟩
      have hle := bfDist_le_walk G s k v m d hm hw
      cases hbf : bfDist G s k v with
      | none => rw [hbf] at hle; exact False.elim hle
      | some d0 =>
        rw [hbf] at hle
        rcases bfDist_sound G s k v d0 hbf with ⟨m0, hm0, hw0⟩
        have hle2 := hmin m0 d0 hm0 hw0
        simp only [leOpt] at hle
        have heq : d0 = d := by omega
        rw [heq]
  · constructor
    · intro hnone m d hm hw
      have hle := bfDist_le_walk G s k v m d hm hw
      rw [hnone] at hle
      exact hle
    · intro hno
      cases hbf : bfDist G s k v with
      | none => rfl
      | some d =>
        rcases bfDist_sound G s k v d hbf with ⟨m, hm, hw⟩
        exact absurd hw (hno m d hm)

/-! ### Walk Operations, Pigeonhole Principle, and Cycle Decomposition -/

/-- Concatenate two walks. -/
def walkAppend {n : Nat} {G : IntWDiGraph n} {u v w : Fin n} {k1 k2 : Nat} {d1 d2 : Int}
    (p1 : WalkData G u v k1 d1) (p2 : WalkData G v w k2 d2) :
    WalkData G u w (k1 + k2) (d1 + d2) :=
  match p2 with
  | .nil _ => by simpa using p1
  | .snoc p2' hwt => by
    have h := WalkData.snoc (walkAppend p1 p2') hwt
    simpa [Nat.add_assoc, Int.add_assoc] using h

/-- Extract the `i`-th vertex along a walk of length `k` (where `0 ≤ i ≤ k`). -/
def walkVertex {n : Nat} {G : IntWDiGraph n} :
    {u v : Fin n} → {k : Nat} → {d : Int} → WalkData G u v k d → (i : Nat) → i ≤ k → Fin n
  | u, _, 0, _, .nil _, _, _ => u
  | _, x, k + 1, _, .snoc p' _, i, _hi =>
    if hlt : i ≤ k then walkVertex p' i hlt else x

/-- Split a walk at vertex index `i ≤ k` into a prefix of length `i` and a suffix of length `k - i`. -/
theorem walk_split {n : Nat} {G : IntWDiGraph n} :
    ∀ {u v : Fin n} {k : Nat} {d : Int} (p : WalkData G u v k d) (i : Nat) (hi : i ≤ k),
      ∃ (d1 d2 : Int), d1 + d2 = d ∧
        Walk G u (walkVertex p i hi) i d1 ∧
        Walk G (walkVertex p i hi) v (k - i) d2
  | u, _, 0, _, .nil _, i, hi => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact ⟨0, 0, rfl, ⟨WalkData.nil u⟩, ⟨WalkData.nil u⟩⟩
  | u, x, k + 1, _, .snoc (d := d') (wt := wt) p' hwt, i, hi => by
    by_cases hle : i ≤ k
    · rcases walk_split p' i hle with ⟨d1, d2, hsum, ⟨p1⟩, ⟨p2⟩⟩
      have hv : walkVertex (WalkData.snoc p' hwt) i hi = walkVertex p' i hle := by
        simp [walkVertex, hle]
      rw [hv]
      have hlen : k + 1 - i = (k - i) + 1 := by omega
      refine ⟨d1, d2 + wt, by omega, ⟨p1⟩, ?_⟩
      rw [hlen]
      exact ⟨WalkData.snoc p2 hwt⟩
    · have hik : i = k + 1 := by omega
      subst hik
      have hv : walkVertex (WalkData.snoc p' hwt) (k + 1) hi = x := by
        simp [walkVertex, Nat.not_succ_le_self]
      rw [hv, Nat.sub_self]
      exact ⟨d' + wt, 0, by omega, ⟨WalkData.snoc p' hwt⟩, ⟨WalkData.nil x⟩⟩

/-- Split a walk at two indices `i < j ≤ k` into three segments whose weights sum to `d`. -/
theorem walk_split_two {n : Nat} {G : IntWDiGraph n} {u v : Fin n} {k : Nat} {d : Int}
    (p : WalkData G u v k d) (i j : Nat) (hij : i < j) (hj : j ≤ k) :
    ∃ (d1 d2 d3 : Int), d1 + d2 + d3 = d ∧
      Walk G u (walkVertex p i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj))) i d1 ∧
      Walk G (walkVertex p i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)))
             (walkVertex p j hj) (j - i) d2 ∧
      Walk G (walkVertex p j hj) v (k - j) d3 := by
  induction p generalizing i j with
  | nil =>
    omega
  | snoc p' hwt ih =>
    rename_i a x k' d' wt
    by_cases hjk : j ≤ k'
    · rcases ih i j hij hjk with ⟨d1, d2, d3, hsum, hp1, hp2, ⟨hp3⟩⟩
      have hvi : walkVertex (WalkData.snoc p' hwt) i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) =
                 walkVertex p' i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hjk)) := by
        have hik : i ≤ k' := by omega
        simp [walkVertex, hik]
      have hvj : walkVertex (WalkData.snoc p' hwt) j hj = walkVertex p' j hjk := by
        simp [walkVertex, hjk]
      rw [hvi, hvj]
      have hlen : k' + 1 - j = (k' - j) + 1 := by omega
      refine ⟨d1, d2, d3 + wt, by omega, hp1, hp2, ?_⟩
      rw [hlen]
      exact ⟨WalkData.snoc hp3 hwt⟩
    · have hjeq : j = k' + 1 := by omega
      subst hjeq
      have hik : i ≤ k' := by omega
      rcases walk_split p' i hik with ⟨d1, d2, hsum, hp1, ⟨hp2⟩⟩
      have hvi : walkVertex (WalkData.snoc p' hwt) i (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) =
                 walkVertex p' i hik := by
        simp [walkVertex, hik]
      have hvj : walkVertex (WalkData.snoc p' hwt) (k' + 1) hj = x := by
        simp [walkVertex, Nat.not_succ_le_self]
      rw [hvi, hvj, Nat.sub_self]
      have hlen : k' + 1 - i = (k' - i) + 1 := by omega
      refine ⟨d1, d2 + wt, 0, by omega, hp1, ?_, ⟨WalkData.nil x⟩⟩
      rw [hlen]
      exact ⟨WalkData.snoc hp2 hwt⟩

/-- Finite Pigeonhole Principle (self-contained). -/
private def shrinkFin {n : Nat} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  if hlt : x.val < a.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ a.isLt)⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ a.val := fun heq => h (Fin.ext heq)
      omega⟩

private theorem shrinkFin_inj {n : Nat} (a x y : Fin (n + 1)) (hx : x ≠ a) (hy : y ≠ a)
    (heq : shrinkFin a x hx = shrinkFin a y hy) : x = y := by
  unfold shrinkFin at heq
  split at heq <;> split at heq
  · exact Fin.ext (by simpa using congrArg Fin.val heq)
  · exfalso
    have hne : y.val ≠ a.val := fun h => hy (Fin.ext h)
    have hv : x.val = y.val - 1 := congrArg Fin.val heq
    omega
  · exfalso
    have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
    have hv : x.val - 1 = y.val := congrArg Fin.val heq
    omega
  · have hnex : x.val ≠ a.val := fun h => hx (Fin.ext h)
    have hney : y.val ≠ a.val := fun h => hy (Fin.ext h)
    have hv : x.val - 1 = y.val - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)

private theorem pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let a : Fin (n + 1) := f last
    by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = a
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · have hne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ a :=
        fun i heq => hhit ⟨i, heq⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        shrinkFin a (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
      rcases pigeonhole g with ⟨i, j, hij, hgeq⟩
      have hfeq := shrinkFin_inj a _ _ (hne i) (hne j) hgeq
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, hfeq⟩

/-- Cycle Decomposition Lemma: Any walk of length `k ≥ n` on `n` vertices contains a repeated
    vertex and decomposes into a prefix, a non-empty cycle, and a suffix. -/
theorem walk_decompose_cycle {n : Nat} {G : IntWDiGraph n} {u v : Fin n} {k : Nat} {d : Int}
    (hw : Walk G u v k d) (hk : n ≤ k) :
    ∃ (x : Fin n) (k1 k2 k3 : Nat) (d1 d2 d3 : Int),
      0 < k2 ∧ k1 + k2 + k3 = k ∧ d1 + d2 + d3 = d ∧
      Walk G u x k1 d1 ∧ Walk G x x k2 d2 ∧ Walk G x v k3 d3 := by
  rcases hw with ⟨p⟩
  let f : Fin (n + 1) → Fin n := fun i => walkVertex p i.val (by omega)
  rcases pigeonhole f with ⟨i, j, hij, hfeq⟩
  have hj_le : j.val ≤ k := by omega
  rcases walk_split_two p i.val j.val hij hj_le with ⟨d1, d2, d3, hsum, hp1, hp2, hp3⟩
  have hveq : walkVertex p i.val (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj_le)) =
              walkVertex p j.val hj_le := hfeq
  rw [hveq] at hp1 hp2
  exact ⟨walkVertex p j.val hj_le, i.val, j.val - i.val, k - j.val, d1, d2, d3,
         by omega, by omega, hsum, hp1, hp2, hp3⟩

/-- If `n > 0` and no negative-weight cycle is reachable from `s`, then every walk from `s`
    to `v` can be replaced by a walk of at most `n - 1` edges with weight at most `d`. -/
theorem walk_shorten_no_neg_cycle {n : Nat} (G : IntWDiGraph n) (s : Fin n)
    (hn : 0 < n) (hno : NoNegCycleReachable G s) :
    ∀ (k : Nat) (v : Fin n) (d : Int),
      Walk G s v k d → ∃ (m : Nat) (d' : Int), m ≤ n - 1 ∧ d' ≤ d ∧ Walk G s v m d' := by
  have hstrong : ∀ (bound k : Nat) (v : Fin n) (d : Int),
      k ≤ bound → Walk G s v k d →
      ∃ (m : Nat) (d' : Int), m ≤ n - 1 ∧ d' ≤ d ∧ Walk G s v m d' := by
    intro bound
    induction bound with
    | zero =>
      intro k v d hk hw
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact ⟨0, d, Nat.zero_le _, Int.le_refl d, hw⟩
    | succ bound ih =>
      intro k v d hk hw
      by_cases hlt : k ≤ n - 1
      · exact ⟨k, d, hlt, Int.le_refl d, hw⟩
      · have hkn : n ≤ k := by omega
        rcases walk_decompose_cycle hw hkn with
          ⟨x, k1, k2, k3, d1, d2, d3, hk2pos, hksum, hdsum, hp1, hp2, hp3⟩
        have hd2_nonneg : 0 ≤ d2 := hno x k1 k2 d1 d2 hk2pos hp1 hp2
        rcases hp1 with ⟨p1⟩
        rcases hp3 with ⟨p3⟩
        have hshort : Walk G s v (k1 + k3) (d1 + d3) := ⟨walkAppend p1 p3⟩
        rcases ih (k1 + k3) v (d1 + d3) (by omega) hshort with ⟨m, d', hm, hd', hwm⟩
        exact ⟨m, d', hm, by omega, hwm⟩
  intro k v d hw
  exact hstrong k k v d (Nat.le_refl k) hw

/-! ### Main Bellman–Ford Theorems -/

/-- Theorem 2 (Optimality & Stability Without Negative Cycles):
    If `n > 0` and no negative-weight cycle is reachable from `s`, then:
    (a) `bfDist G s (n - 1) v` is the exact shortest-walk weight over ALL walks of any length;
    (b) `bfDist G s (n - 1) v = none` iff `v` is unreachable from `s`;
    (c) the `n`-th relaxation round makes no improvement (`bfDist G s n v = bfDist G s (n - 1) v`). -/
theorem bellman_ford_no_neg_cycle {n : Nat} (G : IntWDiGraph n) (s : Fin n)
    (hn : 0 < n) (hno : NoNegCycleReachable G s) :
    (∀ (v : Fin n) (d : Int), bfDist G s (n - 1) v = some d ↔
      (∃ k : Nat, Walk G s v k d) ∧ (∀ (k : Nat) (d' : Int), Walk G s v k d' → d ≤ d')) ∧
    (∀ v : Fin n, bfDist G s (n - 1) v = none ↔ ∀ (k : Nat) (d : Int), ¬ Walk G s v k d) ∧
    (∀ v : Fin n, bfDist G s n v = bfDist G s (n - 1) v) := by
  have hexact := fun v => bfDist_exact_at_most_k G s v (n - 1)
  refine ⟨?_, ?_, ?_⟩
  · -- (a) exact shortest-walk weight over all walks
    intro v d
    constructor
    · intro h
      rcases (hexact v).1 d |>.mp h with ⟨⟨m, _, hw⟩, hmin_m⟩
      refine ⟨⟨m, hw⟩, ?_⟩
      intro k d' hwk
      rcases walk_shorten_no_neg_cycle G s hn hno k v d' hwk with ⟨m', d'', hm', hd'', hwm'⟩
      have hle := hmin_m m' d'' hm' hwm'
      omega
    · rintro ⟨⟨k, hwk⟩, hmin_all⟩
      rcases walk_shorten_no_neg_cycle G s hn hno k v d hwk with ⟨m, d', hm, hd', hwm⟩
      have hge := hmin_all m d' hwm
      have heq : d' = d := by omega
      subst heq
      exact ((hexact v).1 d').mpr ⟨⟨m, hm, hwm⟩, fun m' d'' _ hwm' => hmin_all m' d'' hwm'⟩
  · -- (b) unreachable iff none
    intro v
    constructor
    · intro hnone k d hwk
      rcases walk_shorten_no_neg_cycle G s hn hno k v d hwk with ⟨m, d', hm, _, hwm⟩
      exact ((hexact v).2.mp hnone) m d' hm hwm
    · intro hno_walk
      exact (hexact v).2.mpr (fun m d _ => hno_walk m d)
  · -- (c) n-th round makes no improvement
    intro v
    have hle1 : leOpt (bfDist G s n v) (bfDist G s (n - 1) v) := by
      have hsucc : bfDist G s n v = bfDist G s ((n - 1) + 1) v :=
        congrArg (fun r => bfDist G s r v) (by omega)
      rw [hsucc]
      exact relaxIncomingBelow_le_init G (bfDist G s (n - 1)) v n (Nat.le_refl n)
    have hle2 : leOpt (bfDist G s (n - 1) v) (bfDist G s n v) := by
      cases hbfn : bfDist G s n v with
      | none => cases bfDist G s (n - 1) v <;> simp [leOpt]
      | some d =>
        rcases bfDist_sound G s n v d hbfn with ⟨k, _, hwk⟩
        rcases walk_shorten_no_neg_cycle G s hn hno k v d hwk with ⟨m, d', hm, hd', hwm⟩
        have hle_nm1 := bfDist_le_walk G s (n - 1) v m d' hm hwm
        cases hbfm1 : bfDist G s (n - 1) v with
        | none => rw [hbfm1] at hle_nm1; exact False.elim hle_nm1
        | some dm1 =>
          rw [hbfm1] at hle_nm1
          simp only [leOpt] at hle_nm1 ⊢
          omega
    exact leOpt_antisymm hle1 hle2

/-- Theorem 3 (Negative-Cycle Detection):
    If `n > 0` and the `n`-th relaxation round strictly improves some vertex's distance,
    then a negative-weight cycle reachable from `s` exists. -/
theorem bellman_ford_neg_cycle_detection {n : Nat} (G : IntWDiGraph n) (s : Fin n)
    (hn : 0 < n) (himpr : ∃ v : Fin n, ltOpt (bfDist G s n v) (bfDist G s (n - 1) v)) :
    HasNegCycleReachable G s := by
  apply Classical.byContradiction
  intro hno_neg
  have hno : NoNegCycleReachable G s := by
    intro x k1 k2 d1 d2 hk2 hp1 hp2
    apply Classical.byContradiction
    intro hlt
    exact hno_neg ⟨x, k1, k2, d1, d2, hk2, hp1, hp2, by omega⟩
  have hstable := (bellman_ford_no_neg_cycle G s hn hno).2.2
  rcases himpr with ⟨v, hlt⟩
  rw [hstable v] at hlt
  exact ltOpt_irrefl _ hlt

#print axioms bfDist_exact_at_most_k
#print axioms walk_decompose_cycle
#print axioms bellman_ford_no_neg_cycle
#print axioms bellman_ford_neg_cycle_detection

end Algorithms.BellmanFord
