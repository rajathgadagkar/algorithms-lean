/-
  Theorem 55: Exponential (Galloping) Search — Unbounded Correctness & O(log i) Bound
  (Jon Louis Bentley & Andrew Chi-Chih Yao, 1976,
   "An Almost Optimal Algorithm for Unbounded Searching",
   Information Processing Letters 5(3):82–87)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.ExponentialGallopingSearch

/-- Monotonicity (non-decreasing) predicate for `f : Nat → Nat`. -/
def Monotone (f : Nat → Nat) : Prop :=
  ∀ x y : Nat, x ≤ y → f x ≤ f y

/-- Exact floor base-2 logarithm on `Nat` (`natLog2 0 = 0`, `natLog2 n = ⌊log₂ n⌋` for `n ≥ 1`). -/
def natLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + natLog2 ((n + 2) / 2)

/-- Binary search on half-open interval `[lo, hi)` returning `(result, probes)`. -/
def binSearch (f : Nat → Nat) (target lo hi : Nat) : Option Nat × Nat :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    let v := f mid
    if v = target then
      (some mid, 1)
    else if v < target then
      let r := binSearch f target (mid + 1) hi
      (r.1, r.2 + 1)
    else
      let r := binSearch f target lo mid
      (r.1, r.2 + 1)
  else
    (none, 0)
termination_by hi - lo

/-- Galloping phase: doubles `bound` (`1, 2, 4, ...`) until `target ≤ f bound`,
    returning `(finalBound, gallopProbes)`. -/
def gallopAux (f : Nat → Nat) (target bound : Nat) : Nat → Nat × Nat
  | 0 => (bound, 0)
  | fuel + 1 =>
      if target ≤ f bound then
        (bound, 1)
      else
        let r := gallopAux f target (2 * bound) fuel
        (r.1, r.2 + 1)

/-- Exponential (galloping) search on a monotone function `f : Nat → Nat` with
    explicit probe counter, returning `(result, totalProbes)`. -/
def expSearch (f : Nat → Nat) (target fuel : Nat) : Option Nat × Nat :=
  if f 0 = target then
    (some 0, 1)
  else if target < f 0 then
    (none, 1)
  else
    let g := gallopAux f target 1 (fuel + 1)
    let b := binSearch f target (g.1 / 2) (g.1 + 1)
    (b.1, 1 + g.2 + b.2)

/-! ### Properties of `natLog2` -/

private theorem natLog2_mono : ∀ a b : Nat, a ≤ b → natLog2 a ≤ natLog2 b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a with
    | 0 => simp [natLog2]
    | 1 => simp [natLog2]
    | a' + 2 =>
      match b with
      | 0 => omega
      | 1 => omega
      | b' + 2 =>
        simp only [natLog2]
        have hdiv_lt : (a' + 2) / 2 < a' + 2 := by omega
        have hdiv_le : (a' + 2) / 2 ≤ (b' + 2) / 2 := by omega
        have hrec := ih ((a' + 2) / 2) hdiv_lt ((b' + 2) / 2) hdiv_le
        omega

private theorem natLog2_pow2 : ∀ k : Nat, natLog2 (2 ^ k) = k
  | 0 => by simp [natLog2]
  | k + 1 => by
      have hge : 2 ≤ 2 ^ (k + 1) := by
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]
        omega
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      match hpow : 2 ^ (k + 1) with
      | 0 => omega
      | 1 => omega
      | m + 2 =>
        have hpow' : m + 2 = 2 ^ (k + 1) := hpow.symm
        simp only [natLog2]
        rw [hpow', hdiv, natLog2_pow2 k]
        omega

private theorem le_natLog2_of_pow2_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ natLog2 n := by
  rw [← natLog2_pow2 k]
  exact natLog2_mono (2 ^ k) n h

/-! ### Part 1: Binary Search Correctness & Probe Bound -/

private theorem binSearch_sound (f : Nat → Nat) (target : Nat) :
    ∀ (lo hi idx : Nat), (binSearch f target lo hi).1 = some idx → f idx = target := by
  intro lo hi
  have hrec : ∀ d lo hi idx, hi - lo = d → (binSearch f target lo hi).1 = some idx → f idx = target := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro lo hi idx hd hres
      unfold binSearch at hres
      split at hres
      · rename_i hlt
        dsimp only at hres
        split at hres
        · rename_i heq
          injection hres with hidx
          subst hidx
          exact heq
        · split at hres
          · exact ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) _ hi idx rfl hres
          · exact ih ((lo + (hi - lo) / 2) - lo) (by omega) lo _ idx rfl hres
      · contradiction
  intro idx hres
  exact hrec (hi - lo) lo hi idx rfl hres

private theorem binSearch_complete (f : Nat → Nat) (hmono : Monotone f) (target : Nat) :
    ∀ (lo hi i : Nat), lo ≤ i → i < hi → f i = target →
      ∃ idx, (binSearch f target lo hi).1 = some idx ∧ f idx = target := by
  have hrec : ∀ d lo hi i, hi - lo = d → lo ≤ i → i < hi → f i = target →
      ∃ idx, (binSearch f target lo hi).1 = some idx ∧ f idx = target := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro lo hi i hd hlo hhi hfi
      unfold binSearch
      have hlt : lo < hi := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases heq : f (lo + (hi - lo) / 2) = target
      · simp only [heq, ↓reduceIte]
        exact ⟨lo + (hi - lo) / 2, rfl, heq⟩
      · simp only [heq, ↓reduceIte]
        by_cases hltv : f (lo + (hi - lo) / 2) < target
        · simp only [hltv, ↓reduceIte]
          have hmid_lt : lo + (hi - lo) / 2 < i := by
            by_cases hle : i ≤ lo + (hi - lo) / 2
            · have := hmono i (lo + (hi - lo) / 2) hle
              omega
            · omega
          exact ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi i rfl (by omega) hhi hfi
        · simp only [hltv, ↓reduceIte]
          have hi_lt : i < lo + (hi - lo) / 2 := by
            by_cases hle : lo + (hi - lo) / 2 ≤ i
            · have := hmono (lo + (hi - lo) / 2) i hle
              omega
            · omega
          exact ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2) i rfl hlo hi_lt hfi
  intro lo hi i hlo hhi hfi
  exact hrec (hi - lo) lo hi i rfl hlo hhi hfi

private theorem binSearch_probes_le (f : Nat → Nat) (target : Nat) :
    ∀ (lo hi : Nat), lo < hi → (binSearch f target lo hi).2 ≤ natLog2 (hi - lo) + 1 := by
  have hrec : ∀ d lo hi, hi - lo = d → lo < hi → (binSearch f target lo hi).2 ≤ natLog2 d + 1 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro lo hi hd hlt
      unfold binSearch
      simp only [hlt, ↓reduceDIte]
      split
      · omega
      · split
        · by_cases hsub : lo + (hi - lo) / 2 + 1 < hi
          · have hd' : hi - (lo + (hi - lo) / 2 + 1) ≤ d / 2 := by omega
            have hge2 : 2 ≤ d := by omega
            have hih := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) _ hi rfl hsub
            have hlog_mono : natLog2 (hi - (lo + (hi - lo) / 2 + 1)) ≤ natLog2 (d / 2) :=
              natLog2_mono _ _ hd'
            have hlog_step : natLog2 d = 1 + natLog2 (d / 2) := by
              match d with
              | 0 => omega
              | 1 => omega
              | m + 2 => simp [natLog2]
            omega
          · unfold binSearch
            simp only [hsub, ↓reduceDIte]
            omega
        · by_cases hsub : lo < lo + (hi - lo) / 2
          · have hd' : (lo + (hi - lo) / 2) - lo ≤ d / 2 := by omega
            have hge2 : 2 ≤ d := by omega
            have hih := ih ((lo + (hi - lo) / 2) - lo) (by omega) lo _ rfl hsub
            have hlog_mono : natLog2 ((lo + (hi - lo) / 2) - lo) ≤ natLog2 (d / 2) :=
              natLog2_mono _ _ hd'
            have hlog_step : natLog2 d = 1 + natLog2 (d / 2) := by
              match d with
              | 0 => omega
              | 1 => omega
              | m + 2 => simp [natLog2]
            omega
          · unfold binSearch
            simp only [hsub, ↓reduceDIte]
            omega
  intro lo hi hlt
  exact hrec (hi - lo) lo hi rfl hlt

/-! ### Part 2: Galloping Phase Analysis -/

private theorem gallopAux_spec (f : Nat → Nat) (hmono : Monotone f) (target : Nat) :
    ∀ (fuel k i : Nat),
      0 < i →
      target ≤ f i →
      (∀ j, j < i → f j < target) →
      2 ^ k / 2 < i →
      i ≤ 2 ^ (k + fuel) →
      let g := gallopAux f target (2 ^ k) (fuel + 1)
      ∃ m : Nat,
        k ≤ m ∧
        g.1 = 2 ^ m ∧
        g.2 = m - k + 1 ∧
        2 ^ m / 2 < i ∧
        i ≤ 2 ^ m
  | 0, k, i, _, hfi, _, hlo, hhi => by
      simp only [Nat.add_zero] at hhi
      have hfb : target ≤ f (2 ^ k) := Nat.le_trans hfi (hmono i (2 ^ k) hhi)
      refine ⟨k, Nat.le_refl k, ?_, ?_, hlo, hhi⟩
      · simp [gallopAux, hfb]
      · simp [gallopAux, hfb]
  | fuel + 1, k, i, hi_pos, hfi, hfirst, hlo, hhi => by
      simp only [gallopAux]
      by_cases hfb : target ≤ f (2 ^ k)
      · simp only [hfb, ↓reduceIte]
        have hi_le : i ≤ 2 ^ k := by
          by_cases hlt : 2 ^ k < i
          · have := hfirst (2 ^ k) hlt
            omega
          · omega
        exact ⟨k, Nat.le_refl k, rfl, by omega, hlo, hi_le⟩
      · simp only [hfb, ↓reduceIte]
        have hlt_i : 2 ^ k < i := by
          by_cases hle : i ≤ 2 ^ k
          · have := hmono i (2 ^ k) hle
            omega
          · omega
        have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hmul]
        have hlo' : 2 ^ (k + 1) / 2 < i := by
          rw [Nat.pow_succ]
          omega
        have hhi' : i ≤ 2 ^ (k + 1 + fuel) := by
          have heq : k + 1 + fuel = k + (fuel + 1) := by omega
          rw [heq]
          exact hhi
        obtain ⟨m, hkm, hg1, hg2, hmlo, hmhi⟩ :=
          gallopAux_spec f hmono target fuel (k + 1) i hi_pos hfi hfirst hlo' hhi'
        refine ⟨m, by omega, hg1, ?_, hmlo, hmhi⟩
        change (gallopAux f target (2 ^ (k + 1)) (fuel + 1)).2 + 1 = m - k + 1
        rw [hg2]
        omega

private theorem exists_first_ge (f : Nat → Nat) (target : Nat) :
    ∀ u : Nat, target ≤ f u → ∃ i : Nat, i ≤ u ∧ target ≤ f i ∧ ∀ j, j < i → f j < target
  | 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => by omega⟩
  | u + 1, hu => by
      by_cases hprev : ∃ j, j ≤ u ∧ target ≤ f j
      · obtain ⟨j, hju, hfj⟩ := hprev
        obtain ⟨i, hij, hfi, hmin⟩ := exists_first_ge f target j hfj
        exact ⟨i, by omega, hfi, hmin⟩
      · refine ⟨u + 1, Nat.le_refl _, hu, ?_⟩
        intro j hj
        by_cases hge : target ≤ f j
        · exact False.elim (hprev ⟨j, by omega, hge⟩)
        · omega

/-! ### Part 3: Main Theorems — Soundness, Completeness, and O(log i) Query Bound -/

/-- **Exponential Search Soundness:** Whenever `expSearch` returns `some idx`,
    `f idx = target`. -/
theorem expSearch_sound (f : Nat → Nat) (target fuel idx : Nat)
    (h : (expSearch f target fuel).1 = some idx) :
    f idx = target := by
  unfold expSearch at h
  split at h
  · rename_i h0
    injection h with hidx
    subst hidx
    exact h0
  · split at h
    · contradiction
    · exact binSearch_sound f target _ _ idx h

/-- **Exponential Search Completeness:** On a monotone function `f`, if there
    exists an index `i` with `f i = target` and `i ≤ 2 ^ fuel`, then `expSearch`
    returns `some idx` with `f idx = target`. -/
theorem expSearch_complete (f : Nat → Nat) (hmono : Monotone f) (target fuel i : Nat)
    (hfi : f i = target) (hfuel : i ≤ 2 ^ fuel) :
    ∃ idx, (expSearch f target fuel).1 = some idx ∧ f idx = target := by
  unfold expSearch
  by_cases h0 : f 0 = target
  · simp only [h0, ↓reduceIte]
    exact ⟨0, rfl, h0⟩
  · simp only [h0, ↓reduceIte]
    have hf0_lt : f 0 < target := by
      have hle : f 0 ≤ f i := hmono 0 i (Nat.zero_le i)
      omega
    have hnotgt : ¬ (target < f 0) := by omega
    simp only [hnotgt, ↓reduceIte]
    obtain ⟨i0, hi0_le, hfi0, hfirst⟩ := exists_first_ge f target i (by omega)
    have hi0_pos : 0 < i0 := by
      by_cases hz : i0 = 0
      · subst hz; omega
      · omega
    have hlo0 : 2 ^ 0 / 2 < i0 := by simp [hi0_pos]
    have hhi0 : i0 ≤ 2 ^ (0 + fuel) := by simpa using Nat.le_trans hi0_le hfuel
    obtain ⟨m, _, hg1, _, hmlo, hmhi⟩ :=
      gallopAux_spec f hmono target fuel 0 i0 hi0_pos hfi0 hfirst hlo0 hhi0
    have hfi0_eq : f i0 = target := by
      have hle := hmono i0 i hi0_le
      omega
    rw [hg1]
    exact binSearch_complete f hmono target (2 ^ m / 2) (2 ^ m + 1) i0 (by omega) (by omega) hfi0_eq

/-- **Exponential Search Soundness & Completeness Equivalence:**
    On a monotone function `f` with any upper bound `target ≤ f u` and `u ≤ 2 ^ fuel`,
    `expSearch` finds a solution `idx` with `f idx = target` if and only if
    `∃ i, f i = target`. -/
theorem expSearch_iff (f : Nat → Nat) (hmono : Monotone f) (target fuel u : Nat)
    (hu : target ≤ f u) (hfuel : u ≤ 2 ^ fuel) :
    (∃ idx, (expSearch f target fuel).1 = some idx ∧ f idx = target) ↔
    (∃ i, f i = target) := by
  constructor
  · intro ⟨idx, _, hidx⟩
    exact ⟨idx, hidx⟩
  · intro ⟨i, hfi⟩
    by_cases hiu : i ≤ u
    · exact expSearch_complete f hmono target fuel i hfi (Nat.le_trans hiu hfuel)
    · have hfu : f u = target := by
        have hle := hmono u i (by omega)
        omega
      exact expSearch_complete f hmono target fuel u hfu hfuel

/-- **Output-Sensitive $O(\log i)$ Query Bound (Bentley–Yao 1976):**
    If `f` is monotone and `i` is the first index with `f i ≥ target`
    (with `i ≤ 2 ^ fuel`), then the total number of probes performed by
    `expSearch f target fuel` is at most `2 * natLog2 (i + 1) + 4`. -/
theorem expSearch_probes_le (f : Nat → Nat) (hmono : Monotone f) (target fuel i : Nat)
    (hfi : target ≤ f i) (hfirst : ∀ j, j < i → f j < target) (hfuel : i ≤ 2 ^ fuel) :
    (expSearch f target fuel).2 ≤ 2 * natLog2 (i + 1) + 4 := by
  unfold expSearch
  by_cases h0 : f 0 = target
  · simp only [h0, ↓reduceIte]
    omega
  · simp only [h0, ↓reduceIte]
    by_cases hlt0 : target < f 0
    · simp only [hlt0, ↓reduceIte]
      omega
    · simp only [hlt0, ↓reduceIte]
      have hi_pos : 0 < i := by
        by_cases hz : i = 0
        · subst hz; omega
        · omega
      have hlo0 : 2 ^ 0 / 2 < i := by simp [hi_pos]
      have hhi0 : i ≤ 2 ^ (0 + fuel) := by simpa using hfuel
      obtain ⟨m, _, hg1, hg2, hmlo, _⟩ :=
        gallopAux_spec f hmono target fuel 0 i hi_pos hfi hfirst hlo0 hhi0
      rw [hg1, hg2]
      have hinterval_pos : 2 ^ m / 2 < 2 ^ m + 1 := by omega
      have hbp := binSearch_probes_le f target (2 ^ m / 2) (2 ^ m + 1) hinterval_pos
      match m with
      | 0 =>
        have hlog1 : natLog2 (2 ^ 0 + 1 - 2 ^ 0 / 2) = 1 := by simp [natLog2]
        rw [hlog1] at hbp
        omega
      | m' + 1 =>
        have hpow_div : 2 ^ (m' + 1) / 2 = 2 ^ m' := by
          rw [Nat.pow_succ]
          omega
        rw [hpow_div] at hmlo hbp ⊢
        have hm'_le : m' ≤ natLog2 (i + 1) :=
          le_natLog2_of_pow2_le (by omega)
        have hlen_le : 2 ^ (m' + 1) + 1 - 2 ^ m' ≤ i + 1 := by
          rw [Nat.pow_succ]
          omega
        have hlog_len : natLog2 (2 ^ (m' + 1) + 1 - 2 ^ m') ≤ natLog2 (i + 1) :=
          natLog2_mono _ _ hlen_le
        omega

end Algorithms.ExponentialGallopingSearch

#print axioms Algorithms.ExponentialGallopingSearch.expSearch_sound
#print axioms Algorithms.ExponentialGallopingSearch.expSearch_complete
#print axioms Algorithms.ExponentialGallopingSearch.expSearch_iff
#print axioms Algorithms.ExponentialGallopingSearch.expSearch_probes_le
