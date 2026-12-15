/-
  Theorem 99: Reservoir Sampling — Exact Uniform k/n Inclusion Invariant
  (Waterman, Knuth, Vitter 1985)

  Pure Lean 4 (zero external dependencies, zero sorry).
  Formalizes exact non-negative rationals `NNRat` (`num / den` with `den > 0`)
  and the exact inclusion probability recurrence for `k`-element Reservoir Sampling (`k ≥ 1`):
    - When the `t`-th stream item (`t > k`) arrives, it is selected with probability `k / t`.
    - Each previously held item is evicted with probability `(k / t) * (1 / k)`, so it
      survives with probability `1 - (k / t) * (1 / k) = (t - 1) / t`.
  Proves by induction on `n ≥ k`:
    1. Survival Probability Identity: `1 - (k / t) * (1 / k) = (t - 1) / t`.
    2. General k-Reservoir Uniformity: for any `1 ≤ k ≤ n` and every `i < n`,
       item `i` has exact inclusion probability `k / n`.
    3. Uniform 1-Reservoir Theorem: for `k = 1`, `n ≥ 1`, and every `i < n`,
       item `i` has exact inclusion probability `1 / n`.
    4. Symmetry: any two stream items `i, j < n` have identical inclusion probability.
-/

namespace Algorithms.ReservoirSampling

/-- Exact non-negative rational number `num / den` with `den > 0`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

/-- Rational equivalence via cross-multiplication: `a.num * b.den = b.num * a.den`. -/
def eq (a b : NNRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Zero rational `0 / 1`. -/
def zero : NNRat := ⟨0, 1, Nat.zero_lt_one⟩

/-- Unit rational `1 / 1`. -/
def one : NNRat := ⟨1, 1, Nat.zero_lt_one⟩

/-- Construct a rational `num / den` given `0 < den`. -/
def ofFrac (num den : Nat) (h : 0 < den) : NNRat := ⟨num, den, h⟩

/-- Exact addition of non-negative rationals. -/
def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact multiplication of non-negative rationals. -/
def mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Probability complement `1 - p` for `p ≤ 1` (i.e., `p.num ≤ p.den`). -/
def complement (p : NNRat) (_ : p.num ≤ p.den) : NNRat :=
  ⟨p.den - p.num, p.den, p.den_pos⟩

theorem eq_refl (a : NNRat) : eq a a := rfl

theorem eq_symm {a b : NNRat} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : NNRat} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h1

theorem eq_add_congr {a₁ a₂ b₁ b₂ : NNRat} (ha : eq a₁ a₂) (hb : eq b₁ b₂) :
    eq (add a₁ b₁) (add a₂ b₂) := by
  unfold eq add at *
  simp only [Nat.add_mul]
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b₁.den a₂.den, ← Nat.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
          rw [Nat.mul_comm b₁.den b₂.den, Nat.mul_assoc, Nat.mul_left_comm a₁.den b₂.den,
              ← Nat.mul_assoc, Nat.mul_comm a₁.den b₁.den, Nat.mul_comm b₁.den a₁.den]
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
          rw [Nat.mul_comm a₂.den b₂.den, Nat.mul_assoc, Nat.mul_left_comm a₁.den b₂.den,
              ← Nat.mul_assoc]
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
          rw [Nat.mul_comm a₁.den a₂.den, Nat.mul_assoc, Nat.mul_left_comm b₁.den a₂.den,
              ← Nat.mul_assoc, Nat.mul_comm b₁.den a₁.den]
  rw [h1, h2]

theorem eq_mul_congr {a₁ a₂ b₁ b₂ : NNRat} (ha : eq a₁ a₂) (hb : eq b₁ b₂) :
    eq (mul a₁ b₁) (mul a₂ b₂) := by
  unfold eq mul at *
  calc a₁.num * b₁.num * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b₁.num a₂.den, ← Nat.mul_assoc]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a₁.den b₂.num, ← Nat.mul_assoc]

theorem add_complement_eq_one (p : NNRat) (h : p.num ≤ p.den) :
    eq (add p (complement p h)) one := by
  unfold eq add complement one
  simp only [Nat.mul_one, Nat.one_mul]
  rw [← Nat.add_mul, Nat.add_sub_of_le h]

end NNRat

/-! ### Reservoir Sampling Probability Recurrence -/

/-- Probability `k / t` of selecting the `t`-th stream element into a `k`-reservoir. -/
def selectProb (k t : Nat) (ht : 0 < t) : NNRat :=
  NNRat.ofFrac k t ht

/-- Probability `1 / k` of choosing a particular existing reservoir slot for eviction. -/
def slotProb (k : Nat) (hk : 0 < k) : NNRat :=
  NNRat.ofFrac 1 k hk

/-- Eviction probability `(k / t) * (1 / k)` for an already-held item at step `t`. -/
def evictProb (k : Nat) (hk : 0 < k) (t : Nat) (ht : 0 < t) : NNRat :=
  NNRat.mul (selectProb k t ht) (slotProb k hk)

theorem evictProb_le_one (k : Nat) (hk : 0 < k) (t : Nat) (ht : k ≤ t) :
    (evictProb k hk t (Nat.lt_of_lt_of_le hk ht)).num ≤
    (evictProb k hk t (Nat.lt_of_lt_of_le hk ht)).den := by
  simp only [evictProb, selectProb, slotProb, NNRat.mul, NNRat.ofFrac, Nat.mul_one]
  calc k = 1 * k := (Nat.one_mul k).symm
    _ ≤ t * k := Nat.mul_le_mul_right k (Nat.lt_of_lt_of_le hk ht)

/-- Survival probability `1 - (k / t) * (1 / k)` for an already-held item at step `t ≥ k`. -/
def surviveProb (k : Nat) (hk : 0 < k) (t : Nat) (ht : k ≤ t) : NNRat :=
  NNRat.complement (evictProb k hk t (Nat.lt_of_lt_of_le hk ht)) (evictProb_le_one k hk t ht)

/-- Exact inclusion probability of 0-indexed stream item `i` in a `k`-element reservoir
    after `n` stream items have been processed. -/
def inclusionProb (k : Nat) (hk : 0 < k) : Nat → Nat → NNRat
  | 0, _ => NNRat.zero
  | n + 1, i =>
    if hle : n + 1 ≤ k then
      if i < n + 1 then NNRat.one else NNRat.zero
    else
      if i < n then
        NNRat.mul (inclusionProb k hk n i) (surviveProb k hk (n + 1) (by omega))
      else if i = n then
        selectProb k (n + 1) (Nat.succ_pos n)
      else
        NNRat.zero

/-- Lemma 1 (Survival Probability Identity):
    `1 - (k / t) * (1 / k) = (t - 1) / t` for all `1 ≤ k ≤ t`. -/
theorem surviveProb_eq (k : Nat) (hk : 0 < k) (t : Nat) (ht : k ≤ t) :
    NNRat.eq (surviveProb k hk t ht)
      (NNRat.ofFrac (t - 1) t (Nat.lt_of_lt_of_le hk ht)) := by
  unfold NNRat.eq surviveProb NNRat.complement evictProb selectProb slotProb NNRat.mul NNRat.ofFrac
  simp only [Nat.mul_one]
  calc (t * k - k) * t
      = (t * k - 1 * k) * t := by rw [Nat.one_mul]
    _ = ((t - 1) * k) * t := by rw [← Nat.sub_mul]
    _ = (t - 1) * (t * k) := by rw [Nat.mul_assoc, Nat.mul_comm k t]

/-- Theorem 2 (General `k`-Reservoir Uniformity Invariant):
    For any reservoir size `k ≥ 1`, any stream length `n ≥ k`, and any item `i < n`,
    the exact inclusion probability of item `i` after `n` items is `k / n`. -/
theorem reservoir_k_uniform (k : Nat) (hk : 0 < k) :
    ∀ n : Nat, (hn : k ≤ n) → ∀ i : Nat, i < n →
      NNRat.eq (inclusionProb k hk n i)
        (NNRat.ofFrac k n (Nat.lt_of_lt_of_le hk hn)) := by
  intro n
  induction n with
  | zero =>
    intro hkn
    omega
  | succ m ih =>
    intro hkm i hi
    by_cases hle : m + 1 ≤ k
    · -- Base case: `m + 1 = k`, every item `i < k` is deterministically in the reservoir (prob 1 = k / k).
      have hmk : m + 1 = k := by omega
      simp only [inclusionProb, hle, ↓reduceDIte, hi, ↓reduceIte]
      unfold NNRat.eq NNRat.one NNRat.ofFrac
      simp only [Nat.one_mul, Nat.mul_one]
      exact hmk
    · -- Inductive step: `k ≤ m` and `m + 1 > k`.
      have hkm' : k ≤ m := by omega
      simp only [inclusionProb, hle, ↓reduceDIte]
      by_cases him : i < m
      · -- Previously arrived item `i < m`: survives with probability `(k / m) * (m / (m + 1)) = k / (m + 1)`.
        simp only [him, ↓reduceIte]
        have hprev := ih hkm' i him
        have hsurv := surviveProb_eq k hk (m + 1) hkm
        simp only [Nat.add_sub_cancel] at hsurv
        have hmul := NNRat.eq_mul_congr hprev hsurv
        have hcancel : NNRat.eq
            (NNRat.mul (NNRat.ofFrac k m (Nat.lt_of_lt_of_le hk hkm'))
              (NNRat.ofFrac m (m + 1) (Nat.succ_pos m)))
            (NNRat.ofFrac k (m + 1) (Nat.succ_pos m)) := by
          unfold NNRat.eq NNRat.mul NNRat.ofFrac
          simp only
          rw [Nat.mul_assoc, Nat.mul_comm m (m + 1)]
        exact NNRat.eq_trans hmul hcancel
      · -- Newly arrived item `i = m`: selected directly with probability `k / (m + 1)`.
        have hieq : i = m := by omega
        subst hieq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact NNRat.eq_refl _

/-- Theorem 1 (Uniform 1-Reservoir Theorem):
    For `k = 1`, every item `i < n` has exact probability `1 / n` of being in the
    reservoir after `n ≥ 1` items. -/
theorem reservoir_1_uniform (n : Nat) (hn : 1 ≤ n) (i : Nat) (hi : i < n) :
    NNRat.eq (inclusionProb 1 Nat.zero_lt_one n i) (NNRat.ofFrac 1 n hn) :=
  reservoir_k_uniform 1 Nat.zero_lt_one n hn i hi

/-- Corollary (Symmetry): after `n ≥ k` items, any two items `i, j < n` have
    identical inclusion probability. -/
theorem reservoir_uniform_symmetry (k : Nat) (hk : 0 < k) (n : Nat) (hn : k ≤ n)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    NNRat.eq (inclusionProb k hk n i) (inclusionProb k hk n j) :=
  NNRat.eq_trans
    (reservoir_k_uniform k hk n hn i hi)
    (NNRat.eq_symm (reservoir_k_uniform k hk n hn j hj))

#print axioms surviveProb_eq
#print axioms reservoir_1_uniform
#print axioms reservoir_k_uniform
#print axioms reservoir_uniform_symmetry

end Algorithms.ReservoirSampling
