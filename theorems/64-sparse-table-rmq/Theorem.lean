/-
  Theorem 64: Sparse Table Range Minimum Query (RMQ) — Idempotent O(1) Overlap Correctness
  (Bender–Farach-Colton 2000)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.SparseTableRMQ

/-! ### Range Minimum Specification -/

/-- Minimum of `a l, a (l+1), ..., a (l+d)`. -/
def rangeMinLen (a : Nat → Nat) (l : Nat) : Nat → Nat
  | 0 => a l
  | d + 1 => min (rangeMinLen a l d) (a (l + d + 1))

/-- Range minimum over the closed interval `[l, r]` (for `l ≤ r`). -/
def rangeMin (a : Nat → Nat) (l r : Nat) : Nat :=
  rangeMinLen a l (r - l)

theorem rangeMin_self (a : Nat → Nat) (l : Nat) :
    rangeMin a l l = a l := by
  simp [rangeMin, rangeMinLen]

theorem rangeMinLen_le (a : Nat → Nat) (l d : Nat) :
    ∀ j, l ≤ j → j ≤ l + d → rangeMinLen a l d ≤ a j := by
  induction d with
  | zero =>
    intro j hl hr
    have heq : j = l := by omega
    subst heq
    exact Nat.le_refl _
  | succ d ih =>
    intro j hl hr
    simp only [rangeMinLen]
    by_cases hlast : j = l + d + 1
    · subst hlast
      exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih j hl (by omega))

theorem rangeMinLen_exists (a : Nat → Nat) (l d : Nat) :
    ∃ j, l ≤ j ∧ j ≤ l + d ∧ rangeMinLen a l d = a j := by
  induction d with
  | zero =>
    exact ⟨l, Nat.le_refl l, by omega, rfl⟩
  | succ d ih =>
    simp only [rangeMinLen]
    cases Nat.le_total (rangeMinLen a l d) (a (l + d + 1)) with
    | inl hle =>
      rcases ih with ⟨j, hl, hr, hj⟩
      refine ⟨j, hl, by omega, ?_⟩
      rw [Nat.min_eq_left hle, hj]
    | inr hge =>
      refine ⟨l + d + 1, by omega, by omega, ?_⟩
      rw [Nat.min_eq_right hge]

theorem rangeMin_le {a : Nat → Nat} {l r j : Nat} (hl : l ≤ j) (hr : j ≤ r) :
    rangeMin a l r ≤ a j := by
  unfold rangeMin
  exact rangeMinLen_le a l (r - l) j hl (by omega)

theorem rangeMin_exists (a : Nat → Nat) {l r : Nat} (hlr : l ≤ r) :
    ∃ j, l ≤ j ∧ j ≤ r ∧ rangeMin a l r = a j := by
  unfold rangeMin
  rcases rangeMinLen_exists a l (r - l) with ⟨j, h1, h2, h3⟩
  exact ⟨j, h1, by omega, h3⟩

/-- **Idempotent Overlap Union Lemma**: If two intervals `[l₁, r₁]` and `[l₂, r₂]`
    overlap or touch (`l₁ ≤ l₂`, `l₂ ≤ r₁ + 1`, `r₁ ≤ r₂`, and `l₁ ≤ r₁`, `l₂ ≤ r₂`),
    then the minimum of their range minima equals the range minimum of `[l₁, r₂]`. -/
theorem rangeMin_union_overlap (a : Nat → Nat) {l₁ r₁ l₂ r₂ : Nat}
    (h1 : l₁ ≤ r₁) (h2 : l₂ ≤ r₂) (hl : l₁ ≤ l₂) (hov : l₂ ≤ r₁ + 1) (hr : r₁ ≤ r₂) :
    min (rangeMin a l₁ r₁) (rangeMin a l₂ r₂) = rangeMin a l₁ r₂ := by
  apply Nat.le_antisymm
  · rcases rangeMin_exists a (by omega : l₁ ≤ r₂) with ⟨j, hjl, hjr, hj⟩
    rw [hj]
    cases Nat.lt_or_ge r₁ j with
    | inr hjr1 =>
      exact Nat.le_trans (Nat.min_le_left _ _) (rangeMin_le hjl hjr1)
    | inl hgt =>
      exact Nat.le_trans (Nat.min_le_right _ _) (rangeMin_le (by omega) hjr)
  · apply Nat.le_min.mpr
    constructor
    · rcases rangeMin_exists a h1 with ⟨j, hjl, hjr, hj⟩
      rw [hj]
      exact rangeMin_le hjl (by omega)
    · rcases rangeMin_exists a h2 with ⟨j, hjl, hjr, hj⟩
      rw [hj]
      exact rangeMin_le (by omega) hjr

/-! ### Sparse Table & Floor Log₂ -/

/-- Sparse table `st a k i` stores the minimum over `[i, i + 2^k - 1]`. -/
def st (a : Nat → Nat) : Nat → Nat → Nat
  | 0, i => a i
  | k + 1, i => min (st a k i) (st a k (i + 2 ^ k))

/-- Floor of base-2 logarithm: `log2Floor n = ⌊log₂ n⌋` for `n ≥ 1` (and `0` for `n = 0`). -/
def log2Floor (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else log2Floor (n / 2) + 1
termination_by n

/-- **Sparse Table Specification**: `st a k i` equals `rangeMin a i (i + 2^k - 1)`. -/
theorem st_spec (a : Nat → Nat) (k i : Nat) :
    st a k i = rangeMin a i (i + 2 ^ k - 1) := by
  induction k generalizing i with
  | zero =>
    simp [st, rangeMin_self]
  | succ k ih =>
    simp only [st, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hnext : i + 2 ^ k + 2 ^ k - 1 = i + 2 ^ (k + 1) - 1 := by
      rw [Nat.pow_succ]; omega
    rw [hnext]
    exact rangeMin_union_overlap a (by omega) (by omega) (by omega) (by omega) (by omega)

theorem log2Floor_spec (n : Nat) (hn : 1 ≤ n) :
    2 ^ log2Floor n ≤ n ∧ n < 2 ^ (log2Floor n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold log2Floor
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      have hdiv_ge : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      rcases ih (n / 2) hdiv_lt hdiv_ge with ⟨hlo, hhi⟩
      constructor
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-! ### O(1) Range Minimum Query -/

/-- $O(1)$ Sparse Table RMQ over `[l, r]`. -/
def rmq (a : Nat → Nat) (l r : Nat) : Nat :=
  let k := log2Floor (r - l + 1)
  min (st a k l) (st a k (r + 1 - 2 ^ k))

/-- **Overlap Coverage Lemma**: For `l ≤ r` and `k = log2Floor (r - l + 1)`, the two
    length-$2^k$ blocks `[l, l + 2^k - 1]` and `[r + 1 - 2^k, r]` both lie inside `[l, r]`
    and overlap (or meet), covering the entire interval `[l, r]`. -/
theorem rmq_overlap_coverage {l r : Nat} (hlr : l ≤ r) :
    let k := log2Floor (r - l + 1)
    l + 2 ^ k ≥ r + 1 - 2 ^ k ∧ r + 1 - 2 ^ k ≥ l := by
  dsimp only
  rcases log2Floor_spec (r - l + 1) (by omega) with ⟨hlo, hhi⟩
  rw [Nat.pow_succ] at hhi
  omega

/-- **Exact $O(1)$ RMQ Correctness**: For all `l ≤ r`, `rmq a l r = rangeMin a l r`. -/
theorem rmq_correct (a : Nat → Nat) {l r : Nat} (hlr : l ≤ r) :
    rmq a l r = rangeMin a l r := by
  unfold rmq
  dsimp only
  rcases log2Floor_spec (r - l + 1) (by omega) with ⟨hlo, hhi⟩
  have hpow : 1 ≤ 2 ^ log2Floor (r - l + 1) := Nat.two_pow_pos _
  rw [Nat.pow_succ] at hhi
  rw [st_spec, st_spec]
  have hend : r + 1 - 2 ^ log2Floor (r - l + 1) + 2 ^ log2Floor (r - l + 1) - 1 = r := by omega
  rw [hend]
  exact rangeMin_union_overlap a (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms st_spec
#print axioms log2Floor_spec
#print axioms rmq_overlap_coverage
#print axioms rmq_correct

end Algorithms.SparseTableRMQ
