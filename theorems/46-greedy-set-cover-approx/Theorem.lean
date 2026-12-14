/-
  Theorem 46: Greedy Set Cover: H_n-Approximation Guarantee
  (Johnson 1974, Lovász 1975, Chvátal 1979)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.GreedySetCoverApprox

/-! ### Exact Non-Negative Rationals (`NNRat`) and Harmonic Numbers -/

/-- Exact non-negative rational number represented as `num / den` with `den > 0`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

/-- Embed a natural number into `NNRat`. -/
def ofNat (k : Nat) : NNRat :=
  ⟨k, 1, Nat.zero_lt_one⟩

/-- Unit fraction `1 / k` for `k > 0`. -/
def unitFrac (k : Nat) (hk : 0 < k) : NNRat :=
  ⟨1, k, hk⟩

/-- Addition of non-negative rationals. -/
def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Multiplication of non-negative rationals. -/
def mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Order relation `a ≤ b` on `NNRat` via cross-multiplication. -/
def le (a b : NNRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

instance : Add NNRat := ⟨NNRat.add⟩
instance : Mul NNRat := ⟨NNRat.mul⟩
instance : LE NNRat := ⟨NNRat.le⟩

theorem le_refl (a : NNRat) : a ≤ a :=
  Nat.le_refl _

theorem le_trans {a b c : NNRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have heq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have heq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
    have heq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [heq1, ← heq3]
    exact Nat.le_trans h1 (heq2 ▸ h2)
  exact Nat.le_of_mul_le_mul_right h3 b.den_pos

theorem add_le_add {a b c d : NNRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change a.num * b.den ≤ b.num * a.den at hab
  change c.num * d.den ≤ d.num * c.den at hcd
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have hl : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm c.den b.den d.den]
    have hr : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm d.den a.den c.den, Nat.mul_comm d.den c.den]
    rw [hl, hr]
    exact Nat.mul_le_mul_right _ hab
  have h2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have hl : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm b.den d.den, Nat.mul_left_comm a.den d.den b.den]
    have hr : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm a.den c.den, Nat.mul_left_comm b.den c.den a.den, Nat.mul_comm b.den a.den]
    rw [hl, hr]
    exact Nat.mul_le_mul_right _ hcd
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem mul_le_mul_left (c : NNRat) {a b : NNRat} (hab : a ≤ b) : c * a ≤ c * b := by
  change a.num * b.den ≤ b.num * a.den at hab
  change (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have hl : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm a.num c.den b.den]
  have hr : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm b.num c.den a.den]
  rw [hl, hr]
  exact Nat.mul_le_mul_left _ hab

theorem mul_comm_le (a b : NNRat) : a * b ≤ b * a := by
  change (a.num * b.num) * (b.den * a.den) ≤ (b.num * a.num) * (a.den * b.den)
  rw [Nat.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  exact Nat.le_refl _

theorem ofNat_add_le (a b : Nat) : ofNat (a + b) ≤ ofNat a + ofNat b := by
  change (a + b) * (1 * 1) ≤ (a * 1 + b * 1) * 1
  simp

theorem ofNat_mul_add_le (k : Nat) (a b : NNRat) :
    ofNat k * a + ofNat k * b ≤ ofNat k * (a + b) := by
  change (k * a.num * (1 * b.den) + k * b.num * (1 * a.den)) * (1 * (a.den * b.den)) ≤
         (k * (a.num * b.den + b.num * a.den)) * ((1 * a.den) * (1 * b.den))
  simp only [Nat.one_mul]
  rw [Nat.mul_add]
  have h1 : k * a.num * b.den = k * (a.num * b.den) := Nat.mul_assoc k a.num b.den
  have h2 : k * b.num * a.den = k * (b.num * a.den) := Nat.mul_assoc k b.num a.den
  rw [h1, h2]
  exact Nat.le_refl _

theorem zero_le (a : NNRat) : ofNat 0 ≤ a := by
  change 0 * a.den ≤ a.num * 1
  simp

theorem unitFrac_antitone {i j : Nat} (hi : 0 < i) (hj : 0 < j) (hle : i ≤ j) :
    unitFrac j hj ≤ unitFrac i hi := by
  change 1 * i ≤ 1 * j
  simp [hle]

end NNRat

/-- The `k`-th harmonic number `H_k = ∑_{i=1}^k 1 / i` in exact `NNRat`. -/
def harmonic : Nat → NNRat
  | 0 => NNRat.ofNat 0
  | k + 1 => harmonic k + NNRat.unitFrac (k + 1) (Nat.zero_lt_succ k)

/-- Sum of `c` consecutive unit fractions `∑_{i=1}^c 1 / (a + i)`. -/
def harmonicDiff (a : Nat) : Nat → NNRat
  | 0 => NNRat.ofNat 0
  | c + 1 => harmonicDiff a c + NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _)

private theorem harmonic_split_le (a c : Nat) :
    harmonic a + harmonicDiff a c ≤ harmonic (a + c) := by
  induction c with
  | zero =>
    simp only [harmonicDiff, Nat.add_zero]
    change ((harmonic a).num * 1 + 0 * (harmonic a).den) * (harmonic a).den ≤
           (harmonic a).num * ((harmonic a).den * 1)
    simp
  | succ c ih =>
    have hstep : harmonic a + (harmonicDiff a c + NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _)) ≤
                 (harmonic a + harmonicDiff a c) + NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _) := by
      let x := harmonic a
      let y := harmonicDiff a c
      let z := NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _)
      change (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den) ≤
             ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den))
      have hl : x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den =
                (x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den) := by
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : x.num * (y.den * z.den) = x.num * y.den * z.den := (Nat.mul_assoc _ _ _).symm
        have t2 : y.num * z.den * x.den = y.num * x.den * z.den := by
          rw [Nat.mul_assoc, Nat.mul_comm z.den x.den, ← Nat.mul_assoc]
        have t3 : z.num * y.den * x.den = z.num * (x.den * y.den) := by
          rw [Nat.mul_assoc, Nat.mul_comm y.den x.den]
        rw [t1, t2, t3, Nat.add_assoc]
      have hr : (x.den * y.den) * z.den = x.den * (y.den * z.den) := Nat.mul_assoc _ _ _
      rw [hl, hr]
      exact Nat.le_refl _
    have hadd := NNRat.add_le_add ih (NNRat.le_refl (NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _)))
    exact NNRat.le_trans hstep hadd

/-- Lower bound on the harmonic difference: `c / (a + c) ≤ H_{a+c} - H_a` (for `a + c > 0`). -/
private theorem frac_le_harmonicDiff (a c : Nat) (hpos : 0 < a + c) :
    (⟨c, a + c, hpos⟩ : NNRat) ≤ harmonicDiff a c := by
  suffices ∀ r : Nat, (hr : 0 < r) → a + c ≤ r → (⟨c, r, hr⟩ : NNRat) ≤ harmonicDiff a c from
    this (a + c) hpos (Nat.le_refl _)
  clear hpos
  induction c with
  | zero =>
    intro r hr _
    change 0 * 1 ≤ 0 * r
    simp
  | succ c ih =>
    intro r hr hle
    have hih := ih r hr (by omega)
    have hterm : NNRat.unitFrac r hr ≤ NNRat.unitFrac (a + c + 1) (Nat.zero_lt_succ _) :=
      NNRat.unitFrac_antitone (Nat.zero_lt_succ _) hr (by omega)
    have hsum : (⟨c + 1, r, hr⟩ : NNRat) ≤ (⟨c, r, hr⟩ : NNRat) + NNRat.unitFrac r hr := by
      change (c + 1) * (r * r) ≤ (c * r + 1 * r) * r
      rw [← Nat.add_mul, Nat.mul_assoc]
      exact Nat.le_refl _
    exact NNRat.le_trans hsum (NNRat.add_le_add hih hterm)

/-- **One-Step Charging Inequality:**
    If `r` elements remain uncovered, `c > 0` elements are newly covered (`c ≤ r`), and
    the optimal cover has size `k` with `r ≤ k * c`, then
      `1 + k * H_{r - c} ≤ k * H_r`. -/
theorem one_step_charging_bound {r c k : Nat} (hc : 0 < c) (hcr : c ≤ r) (hr : r ≤ k * c) :
    NNRat.ofNat 1 + NNRat.ofNat k * harmonic (r - c) ≤ NNRat.ofNat k * harmonic r := by
  have hrpos : 0 < r := Nat.lt_of_lt_of_le hc hcr
  have h1 : NNRat.ofNat 1 ≤ NNRat.ofNat k * (⟨c, r, hrpos⟩ : NNRat) := by
    change 1 * (1 * r) ≤ (k * c) * 1
    simp [hr]
  have h2 : (⟨c, r, hrpos⟩ : NNRat) ≤ harmonicDiff (r - c) c := by
    have heq : r - c + c = r := Nat.sub_add_cancel hcr
    have hpos' : 0 < r - c + c := heq.symm ▸ hrpos
    have hbase := frac_le_harmonicDiff (r - c) c hpos'
    have hconv : (⟨c, r, hrpos⟩ : NNRat) ≤ (⟨c, r - c + c, hpos'⟩ : NNRat) := by
      change c * (r - c + c) ≤ c * r
      rw [heq]
      exact Nat.le_refl _
    exact NNRat.le_trans hconv hbase
  have h3 : NNRat.ofNat 1 ≤ NNRat.ofNat k * harmonicDiff (r - c) c :=
    NNRat.le_trans h1 (NNRat.mul_le_mul_left (NNRat.ofNat k) h2)
  have h4 : NNRat.ofNat 1 + NNRat.ofNat k * harmonic (r - c) ≤
            NNRat.ofNat k * harmonic (r - c) + NNRat.ofNat k * harmonicDiff (r - c) c := by
    have hcomm : NNRat.ofNat 1 + NNRat.ofNat k * harmonic (r - c) ≤
                 NNRat.ofNat k * harmonic (r - c) + NNRat.ofNat 1 := by
      let x := NNRat.ofNat 1
      let y := NNRat.ofNat k * harmonic (r - c)
      change (x.num * y.den + y.num * x.den) * (y.den * x.den) ≤
             (y.num * x.den + x.num * y.den) * (x.den * y.den)
      rw [Nat.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
      exact Nat.le_refl _
    exact NNRat.le_trans hcomm (NNRat.add_le_add (NNRat.le_refl _) h3)
  have h5 : NNRat.ofNat k * harmonic (r - c) + NNRat.ofNat k * harmonicDiff (r - c) c ≤
            NNRat.ofNat k * (harmonic (r - c) + harmonicDiff (r - c) c) :=
    NNRat.ofNat_mul_add_le k _ _
  have h6 : harmonic (r - c) + harmonicDiff (r - c) c ≤ harmonic r := by
    have hsp := harmonic_split_le (r - c) c
    have heq : r - c + c = r := Nat.sub_add_cancel hcr
    rwa [heq] at hsp
  exact NNRat.le_trans h4 (NNRat.le_trans h5 (NNRat.mul_le_mul_left (NNRat.ofNat k) h6))

/-! ### Finite Set Cover Formalization -/

/-- A list of subsets `C` is a valid cover of `Fin n` if every element lies in some `S ∈ C`. -/
def IsCover {n : Nat} (C : List (Fin n → Bool)) : Prop :=
  ∀ x : Fin n, ∃ S ∈ C, S x = true

/-- Union of a coverage bitmask with a subset `S`. -/
def unionMask {n : Nat} (covered S : Fin n → Bool) : Fin n → Bool :=
  fun x => covered x || S x

/-- List of currently uncovered elements in `Fin n`. -/
def uncoveredList {n : Nat} (covered : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun x => !covered x)

/-- Number of currently uncovered elements. -/
def uncoveredCount {n : Nat} (covered : Fin n → Bool) : Nat :=
  (uncoveredList covered).length

/-- Number of currently uncovered elements newly covered by subset `S`. -/
def newCov {n : Nat} (S covered : Fin n → Bool) : Nat :=
  ((uncoveredList covered).filter S).length

/-- Pick a subset from `sets` maximizing `newCov S covered` (given current best `best`). -/
def bestSetAux {n : Nat} (covered : Fin n → Bool) (best : Fin n → Bool) :
    List (Fin n → Bool) → (Fin n → Bool)
  | [] => best
  | S :: rest =>
    if newCov best covered < newCov S covered then
      bestSetAux covered S rest
    else
      bestSetAux covered best rest

/-- Pick a subset from `sets` maximizing `newCov S covered` (returns empty set if `sets = []`). -/
def bestSet {n : Nat} (sets : List (Fin n → Bool)) (covered : Fin n → Bool) : Fin n → Bool :=
  match sets with
  | [] => fun _ => false
  | S :: rest => bestSetAux covered S rest

/-- Fuel-bounded greedy Set Cover loop: at each step, pick the set covering the most
    uncovered elements and add it to the cover until all elements are covered. -/
def greedyLoop {n : Nat} : Nat → List (Fin n → Bool) → (Fin n → Bool) → List (Fin n → Bool)
  | 0, _, _ => []
  | fuel + 1, sets, covered =>
    if uncoveredCount covered == 0 then []
    else
      let best := bestSet sets covered
      if newCov best covered == 0 then []
      else best :: greedyLoop fuel sets (unionMask covered best)

/-- **Greedy Set Cover Algorithm:** Starts with no elements covered and runs `greedyLoop`
    for at most `n` iterations. -/
def greedySetCover {n : Nat} (sets : List (Fin n → Bool)) : List (Fin n → Bool) :=
  greedyLoop n sets (fun _ => false)

/-! ### Helper Lemmas on Filtering, Uncovered Counts, and `bestSet` -/

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons]
    cases hp : p hd <;> simp <;> omega

private theorem filter_filter_eq {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).filter q = l.filter (fun x => p x && q x) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    cases hp : p hd <;> cases hq : q hd <;> simp [hq, ih]

private theorem uncoveredList_union {n : Nat} (covered S : Fin n → Bool) :
    uncoveredList (unionMask covered S) = (uncoveredList covered).filter (fun x => !S x) := by
  unfold uncoveredList unionMask
  rw [filter_filter_eq]
  congr 1
  funext x
  cases covered x <;> cases S x <;> rfl

theorem uncoveredCount_union_add {n : Nat} (covered S : Fin n → Bool) :
    uncoveredCount (unionMask covered S) + newCov S covered = uncoveredCount covered := by
  unfold uncoveredCount newCov
  rw [uncoveredList_union]
  exact length_filter_add_not (uncoveredList covered) S

theorem newCov_le_uncoveredCount {n : Nat} (S covered : Fin n → Bool) :
    newCov S covered ≤ uncoveredCount covered := by
  have := uncoveredCount_union_add covered S
  omega

theorem uncoveredCount_false (n : Nat) :
    uncoveredCount (fun _ : Fin n => false) = n := by
  unfold uncoveredCount uncoveredList
  have hfilt : (List.finRange n).filter (fun _ : Fin n => !false) = List.finRange n := by
    induction (List.finRange n) with
    | nil => rfl
    | cons hd tl ih => simp
  rw [hfilt, List.length_finRange]

private theorem all_covered_of_uncoveredCount_zero {n : Nat} {covered : Fin n → Bool}
    (h0 : uncoveredCount covered = 0) : ∀ x : Fin n, covered x = true := by
  intro x
  cases hx : covered x with
  | true => rfl
  | false =>
    have hmem : x ∈ uncoveredList covered := by
      unfold uncoveredList
      rw [List.mem_filter]
      exact ⟨List.mem_finRange x, by simp [hx]⟩
    have hne : uncoveredList covered ≠ [] := by
      intro hemp
      rw [hemp] at hmem
      cases hmem
    unfold uncoveredCount at h0
    cases hlist : uncoveredList covered with
    | nil => exact absurd hlist hne
    | cons hd tl =>
      rw [hlist] at h0
      simp at h0

private theorem bestSetAux_mem_and_max {n : Nat} (covered : Fin n → Bool)
    (best : Fin n → Bool) (sets : List (Fin n → Bool)) :
    (bestSetAux covered best sets = best ∨ bestSetAux covered best sets ∈ sets) ∧
    newCov best covered ≤ newCov (bestSetAux covered best sets) covered ∧
    ∀ S ∈ sets, newCov S covered ≤ newCov (bestSetAux covered best sets) covered := by
  induction sets generalizing best with
  | nil =>
    exact ⟨Or.inl rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | cons hd tl ih =>
    simp only [bestSetAux]
    by_cases hlt : newCov best covered < newCov hd covered
    · simp only [hlt, ↓reduceIte]
      have ⟨hmem, hle_hd, hmax_tl⟩ := ih hd
      refine ⟨?_, Nat.le_trans (Nat.le_of_lt hlt) hle_hd, ?_⟩
      · rcases hmem with heq | htl
        · right; rw [heq]; exact List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem hd htl)
      · intro S hS
        simp only [List.mem_cons] at hS
        rcases hS with rfl | htl
        · exact hle_hd
        · exact hmax_tl S htl
    · simp only [hlt, ↓reduceIte]
      have ⟨hmem, hle_best, hmax_tl⟩ := ih best
      refine ⟨?_, hle_best, ?_⟩
      · rcases hmem with heq | htl
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem hd htl)
      · intro S hS
        simp only [List.mem_cons] at hS
        rcases hS with rfl | htl
        · exact Nat.le_trans (Nat.le_of_not_lt hlt) hle_best
        · exact hmax_tl S htl

theorem bestSet_mem {n : Nat} {sets : List (Fin n → Bool)} (hne : sets ≠ [])
    (covered : Fin n → Bool) : bestSet sets covered ∈ sets := by
  cases sets with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    simp only [bestSet]
    rcases (bestSetAux_mem_and_max covered hd tl).1 with heq | htl
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd htl

theorem le_newCov_bestSet {n : Nat} {sets : List (Fin n → Bool)} {S : Fin n → Bool}
    (hS : S ∈ sets) (covered : Fin n → Bool) :
    newCov S covered ≤ newCov (bestSet sets covered) covered := by
  cases sets with
  | nil => cases hS
  | cons hd tl =>
    simp only [bestSet]
    have ⟨_, hle_hd, hmax_tl⟩ := bestSetAux_mem_and_max covered hd tl
    simp only [List.mem_cons] at hS
    rcases hS with rfl | htl
    · exact hle_hd
    · exact hmax_tl S htl

/-! ### Pigeonhole / Averaging Lemma for Any Cover `opt` -/

private def sumFilter {n : Nat} (xs : List (Fin n)) : List (Fin n → Bool) → Nat
  | [] => 0
  | S :: rest => (xs.filter S).length + sumFilter xs rest

private theorem sumFilter_mono_list {n : Nat} (xs : List (Fin n)) (p : Fin n → Bool)
    (C : List (Fin n → Bool)) :
    sumFilter (xs.filter p) C ≤ sumFilter xs C := by
  induction C with
  | nil => exact Nat.le_refl 0
  | cons S rest ih =>
    simp only [sumFilter]
    have h1 : ((xs.filter p).filter S).length ≤ (xs.filter S).length := by
      clear ih rest
      induction xs with
      | nil => simp
      | cons hd tl ihtl =>
        cases hp : p hd <;> cases hS : S hd <;>
          simp only [List.filter_cons, hp, hS, List.length_cons, ↓reduceIte, Bool.false_eq_true] <;>
          omega
    exact Nat.add_le_add h1 ih

private theorem pigeonhole_cover_aux {n : Nat} (C : List (Fin n → Bool)) (xs : List (Fin n))
    (hcov : ∀ x ∈ xs, ∃ S ∈ C, S x = true) :
    xs.length ≤ sumFilter xs C := by
  induction C generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [sumFilter]
    | cons hd tl =>
      have ⟨S, hS, _⟩ := hcov hd List.mem_cons_self
      cases hS
  | cons S rest ih =>
    simp only [sumFilter]
    have hsplit := length_filter_add_not xs S
    have hrest_cov : ∀ x ∈ xs.filter (fun y => !S y), ∃ T ∈ rest, T x = true := by
      intro x hx
      rw [List.mem_filter] at hx
      rcases hx with ⟨hxmem, hnotS⟩
      have ⟨T, hTmem, hTx⟩ := hcov x hxmem
      simp only [List.mem_cons] at hTmem
      rcases hTmem with rfl | hTrest
      · simp [hTx] at hnotS
      · exact ⟨T, hTrest, hTx⟩
    have hih := ih (xs.filter (fun y => !S y)) hrest_cov
    have hmono := sumFilter_mono_list xs (fun y => !S y) rest
    omega

private theorem sumFilter_le_mul_max {n : Nat} (xs : List (Fin n)) (C : List (Fin n → Bool))
    (M : Nat) (hM : ∀ S ∈ C, (xs.filter S).length ≤ M) :
    sumFilter xs C ≤ C.length * M := by
  induction C with
  | nil => simp [sumFilter]
  | cons S rest ih =>
    simp only [sumFilter, List.length_cons]
    have hS := hM S List.mem_cons_self
    have hrest := ih (fun T hT => hM T (List.mem_cons_of_mem S hT))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Averaging / Pigeonhole Lemma:**
    If `opt ⊆ sets` is a valid cover of `Fin n`, then the greedy choice `bestSet sets covered`
    covers at least `uncoveredCount covered / opt.length` elements:
      `uncoveredCount covered ≤ opt.length * newCov (bestSet sets covered) covered`. -/
theorem greedy_step_averaging {n : Nat} {sets opt : List (Fin n → Bool)}
    (hsub : ∀ S ∈ opt, S ∈ sets) (hopt : IsCover opt) (covered : Fin n → Bool) :
    uncoveredCount covered ≤ opt.length * newCov (bestSet sets covered) covered := by
  have hcov : ∀ x ∈ uncoveredList covered, ∃ S ∈ opt, S x = true :=
    fun x _ => hopt x
  have h1 : uncoveredCount covered ≤ sumFilter (uncoveredList covered) opt :=
    pigeonhole_cover_aux opt (uncoveredList covered) hcov
  have h2 : sumFilter (uncoveredList covered) opt ≤ opt.length * newCov (bestSet sets covered) covered :=
    sumFilter_le_mul_max (uncoveredList covered) opt (newCov (bestSet sets covered) covered)
      (fun S hS => le_newCov_bestSet (hsub S hS) covered)
  exact Nat.le_trans h1 h2

/-! ### Part 1: Feasibility of Greedy Set Cover -/

private theorem greedyLoop_covers_and_sub {n : Nat} (fuel : Nat)
    (sets : List (Fin n → Bool)) (covered : Fin n → Bool)
    (hcov_sets : IsCover sets) (hfuel : uncoveredCount covered ≤ fuel) :
    (∀ S ∈ greedyLoop fuel sets covered, S ∈ sets) ∧
    (∀ x : Fin n, covered x = true ∨ ∃ S ∈ greedyLoop fuel sets covered, S x = true) := by
  induction fuel generalizing covered with
  | zero =>
    have h0 : uncoveredCount covered = 0 := by omega
    refine ⟨(fun _ h => by cases h), fun x => Or.inl (all_covered_of_uncoveredCount_zero h0 x)⟩
  | succ fuel ih =>
    simp only [greedyLoop]
    by_cases h0 : uncoveredCount covered == 0
    · simp only [h0, ↓reduceIte]
      have h0' : uncoveredCount covered = 0 := beq_iff_eq.mp h0
      exact ⟨(fun _ h => by cases h), fun x => Or.inl (all_covered_of_uncoveredCount_zero h0' x)⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < uncoveredCount covered := by
        have hne : uncoveredCount covered ≠ 0 := fun heq => h0 (beq_iff_eq.mpr heq)
        omega
      have havg := greedy_step_averaging (fun _ h => h) hcov_sets covered
      have hcpos : 0 < newCov (bestSet sets covered) covered := by
        cases hc : newCov (bestSet sets covered) covered with
        | zero => rw [hc, Nat.mul_zero] at havg; omega
        | succ _ => exact Nat.zero_lt_succ _
      have hcne : (newCov (bestSet sets covered) covered == 0) = false := by
        cases hc : newCov (bestSet sets covered) covered with
        | zero => omega
        | succ _ => rfl
      simp only [hcne, Bool.false_eq_true, ↓reduceIte]
      have hsets_ne : sets ≠ [] := by
        intro hemp
        rw [hemp] at havg
        simp at havg
        omega
      have hbest_mem : bestSet sets covered ∈ sets := bestSet_mem hsets_ne covered
      have hsub_cnt := uncoveredCount_union_add covered (bestSet sets covered)
      have hfuel' : uncoveredCount (unionMask covered (bestSet sets covered)) ≤ fuel := by omega
      have ⟨hsub_rec, hcov_rec⟩ := ih (unionMask covered (bestSet sets covered)) hfuel'
      constructor
      · intro S hS
        simp only [List.mem_cons] at hS
        rcases hS with rfl | htl
        · exact hbest_mem
        · exact hsub_rec S htl
      · intro x
        rcases hcov_rec x with hmask | ⟨S, hSmem, hSx⟩
        · unfold unionMask at hmask
          cases hcx : covered x with
          | true => exact Or.inl rfl
          | false =>
            simp [hcx] at hmask
            exact Or.inr ⟨bestSet sets covered, List.mem_cons_self, hmask⟩
        · exact Or.inr ⟨S, List.mem_cons_of_mem _ hSmem, hSx⟩

/-- **Feasibility Theorem:**
    If the family `sets` covers `Fin n`, then `greedySetCover sets` returns a valid
    cover of `Fin n` consisting solely of subsets from `sets`. -/
theorem greedySetCover_feasible {n : Nat} (sets : List (Fin n → Bool))
    (hcov : IsCover sets) :
    (∀ S ∈ greedySetCover sets, S ∈ sets) ∧ IsCover (greedySetCover sets) := by
  have hfuel : uncoveredCount (fun _ : Fin n => false) ≤ n := by
    rw [uncoveredCount_false]
    exact Nat.le_refl n
  have ⟨hsub, hres⟩ := greedyLoop_covers_and_sub n sets (fun _ => false) hcov hfuel
  refine ⟨hsub, fun x => ?_⟩
  rcases hres x with hfalse | hex
  · cases hfalse
  · exact hex

/-! ### Part 2 & 3: Charging Bound and `H_n`-Approximation Guarantee -/

/-- **Inductive Charging Bound:**
    Starting from any mask `covered` with `r = uncoveredCount covered ≤ fuel`, the number
    of sets added by `greedyLoop` satisfies
      `|greedyLoop fuel sets covered| ≤ |opt| * H_r`
    in exact `NNRat`. -/
theorem greedyLoop_charging_bound {n : Nat} (fuel : Nat)
    (sets opt : List (Fin n → Bool)) (covered : Fin n → Bool)
    (hsub : ∀ S ∈ opt, S ∈ sets) (hopt : IsCover opt)
    (hfuel : uncoveredCount covered ≤ fuel) :
    NNRat.ofNat (greedyLoop fuel sets covered).length ≤
      NNRat.ofNat opt.length * harmonic (uncoveredCount covered) := by
  induction fuel generalizing covered with
  | zero =>
    simp only [greedyLoop, List.length_nil]
    exact NNRat.zero_le _
  | succ fuel ih =>
    simp only [greedyLoop]
    by_cases h0 : uncoveredCount covered == 0
    · simp only [h0, ↓reduceIte, List.length_nil]
      exact NNRat.zero_le _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < uncoveredCount covered := by
        have hne : uncoveredCount covered ≠ 0 := fun heq => h0 (beq_iff_eq.mpr heq)
        omega
      have havg := greedy_step_averaging hsub hopt covered
      have hcpos : 0 < newCov (bestSet sets covered) covered := by
        cases hc : newCov (bestSet sets covered) covered with
        | zero => rw [hc, Nat.mul_zero] at havg; omega
        | succ _ => exact Nat.zero_lt_succ _
      have hcne : (newCov (bestSet sets covered) covered == 0) = false := by
        cases hc : newCov (bestSet sets covered) covered with
        | zero => omega
        | succ _ => rfl
      simp only [hcne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hsub_cnt := uncoveredCount_union_add covered (bestSet sets covered)
      have hcr : newCov (bestSet sets covered) covered ≤ uncoveredCount covered := by omega
      have hfuel' : uncoveredCount (unionMask covered (bestSet sets covered)) ≤ fuel := by omega
      have hrem_eq : uncoveredCount (unionMask covered (bestSet sets covered)) =
                     uncoveredCount covered - newCov (bestSet sets covered) covered := by omega
      have hih := ih (unionMask covered (bestSet sets covered)) hfuel'
      rw [hrem_eq] at hih
      have h1 : NNRat.ofNat ((greedyLoop fuel sets (unionMask covered (bestSet sets covered))).length + 1) ≤
                NNRat.ofNat 1 + NNRat.ofNat (greedyLoop fuel sets (unionMask covered (bestSet sets covered))).length := by
        have hcomm : (greedyLoop fuel sets (unionMask covered (bestSet sets covered))).length + 1 =
                     1 + (greedyLoop fuel sets (unionMask covered (bestSet sets covered))).length :=
          Nat.add_comm _ 1
        rw [hcomm]
        exact NNRat.ofNat_add_le 1 _
      have h2 : NNRat.ofNat 1 + NNRat.ofNat (greedyLoop fuel sets (unionMask covered (bestSet sets covered))).length ≤
                NNRat.ofNat 1 + NNRat.ofNat opt.length * harmonic (uncoveredCount covered - newCov (bestSet sets covered) covered) :=
        NNRat.add_le_add (NNRat.le_refl _) hih
      have h3 := one_step_charging_bound hcpos hcr havg
      exact NNRat.le_trans h1 (NNRat.le_trans h2 h3)

/-- **`H_n`-Approximation Guarantee for Greedy Set Cover (Johnson 1974, Lovász 1975, Chvátal 1979):**
    For any finite universe `Fin n`, family `sets`, and any valid subcover `opt ⊆ sets`,
      `|greedySetCover sets| ≤ H_n * |opt|`
    in exact non-negative rational arithmetic (`NNRat`). -/
theorem greedySetCover_harmonic_approx {n : Nat} (sets opt : List (Fin n → Bool))
    (hsub : ∀ S ∈ opt, S ∈ sets) (hopt : IsCover opt) :
    NNRat.ofNat (greedySetCover sets).length ≤ harmonic n * NNRat.ofNat opt.length := by
  have hfuel : uncoveredCount (fun _ : Fin n => false) ≤ n := by
    rw [uncoveredCount_false]
    exact Nat.le_refl n
  have hbound := greedyLoop_charging_bound n sets opt (fun _ => false) hsub hopt hfuel
  rw [uncoveredCount_false] at hbound
  exact NNRat.le_trans hbound (NNRat.mul_comm_le (NNRat.ofNat opt.length) (harmonic n))

end Algorithms.GreedySetCoverApprox

#print axioms Algorithms.GreedySetCoverApprox.one_step_charging_bound
#print axioms Algorithms.GreedySetCoverApprox.greedy_step_averaging
#print axioms Algorithms.GreedySetCoverApprox.greedySetCover_feasible
#print axioms Algorithms.GreedySetCoverApprox.greedyLoop_charging_bound
#print axioms Algorithms.GreedySetCoverApprox.greedySetCover_harmonic_approx
