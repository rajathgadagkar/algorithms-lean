/-
  Theorem 94: Horner's Method & Synthetic Division (Ruffini's Rule)
  Pure Lean 4 (v4.36.0), zero external dependencies.
-/

namespace Algorithms.HornerSyntheticDivision

/-- Polynomials are represented as lists of integer coefficients in ascending
    power order: `[a₀, a₁, ..., aₙ]` represents `a₀ + a₁ x + ... + aₙ xⁿ`. -/
abbrev Poly := List Int

/-- Auxiliary naive power-sum evaluation starting at degree `k`. -/
def evalNaiveAux : Poly → Int → Nat → Int
  | [], _, _ => 0
  | a :: ps, x, k => a * x ^ k + evalNaiveAux ps x (k + 1)

/-- Naive power-sum polynomial evaluation `∑ aₖ xᵏ`. -/
def evalNaive (p : Poly) (x : Int) : Int :=
  evalNaiveAux p x 0

/-- Horner's nested evaluation method: `a₀ + x * (a₁ + x * (...))`. -/
def evalHorner : Poly → Int → Int
  | [], _ => 0
  | a :: ps, x => a + x * evalHorner ps x

/-- Coefficient-wise polynomial addition. -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

/-- Scalar multiplication of a polynomial. -/
def polyScale (c : Int) : Poly → Poly
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

/-- Polynomial multiplication via convolution. -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

/-- Ruffini's synthetic division of `p(x)` by `(x - r)`, returning `(quotient, remainder)`.
    Recurses to the leading coefficient and propagates the running remainder downward. -/
def synDiv : Poly → Int → Poly × Int
  | [], _ => ([], 0)
  | a :: ps, r =>
    let (q, rem) := synDiv ps r
    (rem :: q, a + r * rem)

/-- Quotient polynomial produced by synthetic division of `p` by `(x - r)`. -/
def synDivQuot (p : Poly) (r : Int) : Poly :=
  (synDiv p r).1

/-- Remainder produced by synthetic division of `p` by `(x - r)`. -/
def synDivRem (p : Poly) (r : Int) : Int :=
  (synDiv p r).2

/-! ### Part 1: Horner's Method Equivalence -/

private theorem evalNaiveAux_shift (p : Poly) (x : Int) (k : Nat) :
    evalNaiveAux p x (k + 1) = x * evalNaiveAux p x k := by
  induction p generalizing k with
  | nil => simp [evalNaiveAux]
  | cons a ps ih =>
    simp only [evalNaiveAux, ih (k + 1), Int.mul_add]
    have hpow : a * x ^ (k + 1) = x * (a * x ^ k) := by
      rw [Int.pow_succ, Int.mul_comm (x ^ k) x, Int.mul_left_comm]
    rw [hpow]

/-- Main Theorem 1 (Horner Equivalence):
    Horner's method produces the exact same value as naive power-sum evaluation. -/
theorem evalHorner_eq_evalNaive (p : Poly) (x : Int) :
    evalHorner p x = evalNaive p x := by
  unfold evalNaive
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [evalHorner, evalNaiveAux, Int.pow_zero, Int.mul_one, evalNaiveAux_shift, ih]

/-! ### Polynomial Ring Homomorphism Properties -/

theorem evalHorner_polyAdd (p q : Poly) (x : Int) :
    evalHorner (polyAdd p q) x = evalHorner p x + evalHorner q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalHorner]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalHorner]
    | cons b qs =>
      simp only [polyAdd, evalHorner, ih qs, Int.mul_add]
      omega

theorem evalHorner_polyScale (c : Int) (p : Poly) (x : Int) :
    evalHorner (polyScale c p) x = c * evalHorner p x := by
  induction p with
  | nil => simp [polyScale, evalHorner]
  | cons a ps ih =>
    simp only [polyScale, evalHorner, ih, Int.mul_add, Int.mul_left_comm x c]

theorem evalHorner_polyMul (p q : Poly) (x : Int) :
    evalHorner (polyMul p q) x = evalHorner p x * evalHorner q x := by
  induction p with
  | nil => simp [polyMul, evalHorner]
  | cons a ps ih =>
    simp only [polyMul, evalHorner_polyAdd, evalHorner_polyScale, evalHorner, Int.zero_add, ih,
      Int.add_mul, Int.mul_assoc]

/-! ### Part 2: Synthetic Division, Polynomial Remainder Theorem & Factor Theorem -/

/-- The remainder produced by synthetic division of `p` by `(x - r)` equals `evalHorner p r`. -/
theorem synDivRem_eq_evalHorner (p : Poly) (r : Int) :
    synDivRem p r = evalHorner p r := by
  unfold synDivRem
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [synDiv, evalHorner, ih]

/-- Ruffini's Rule (Synthetic Division Identity):
    `evalHorner p x = (x - r) * evalHorner (synDivQuot p r) x + synDivRem p r`. -/
theorem synDiv_spec (p : Poly) (r x : Int) :
    evalHorner p x = (x - r) * evalHorner (synDivQuot p r) x + synDivRem p r := by
  unfold synDivQuot synDivRem
  induction p with
  | nil => simp [synDiv, evalHorner]
  | cons a ps ih =>
    simp only [synDiv, evalHorner] at ih ⊢
    rw [ih]
    have halg : a + x * ((x - r) * evalHorner (synDiv ps r).1 x + (synDiv ps r).2) =
        (x - r) * ((synDiv ps r).2 + x * evalHorner (synDiv ps r).1 x) +
        (a + r * (synDiv ps r).2) := by
      have h1 : x * ((x - r) * evalHorner (synDiv ps r).1 x + (synDiv ps r).2) =
          x * ((x - r) * evalHorner (synDiv ps r).1 x) + x * (synDiv ps r).2 :=
        Int.mul_add _ _ _
      have h2 : (x - r) * ((synDiv ps r).2 + x * evalHorner (synDiv ps r).1 x) =
          (x - r) * (synDiv ps r).2 + (x - r) * (x * evalHorner (synDiv ps r).1 x) :=
        Int.mul_add _ _ _
      have h3 : (x - r) * (synDiv ps r).2 = x * (synDiv ps r).2 - r * (synDiv ps r).2 :=
        Int.sub_mul _ _ _
      have h4 : x * ((x - r) * evalHorner (synDiv ps r).1 x) =
          (x - r) * (x * evalHorner (synDiv ps r).1 x) :=
        Int.mul_left_comm x (x - r) (evalHorner (synDiv ps r).1 x)
      rw [h1, h2, h3, h4]
      omega
    exact halg

/-- Main Theorem 2a (Polynomial Remainder Theorem / Ruffini's Rule):
    `evalHorner p x = (x - r) * evalHorner (synDivQuot p r) x + evalHorner p r`. -/
theorem polynomial_remainder_theorem (p : Poly) (r x : Int) :
    evalHorner p x = (x - r) * evalHorner (synDivQuot p r) x + evalHorner p r := by
  rw [← synDivRem_eq_evalHorner p r]
  exact synDiv_spec p r x

/-- Main Theorem 2b (Polynomial Factor Theorem):
    `r` is a root of `p` iff `(x - r)` divides `p` as a polynomial function. -/
theorem polynomial_factor_theorem (p : Poly) (r : Int) :
    evalHorner p r = 0 ↔ ∃ q : Poly, ∀ x : Int, evalHorner p x = (x - r) * evalHorner q x := by
  constructor
  · intro hroot
    refine ⟨synDivQuot p r, fun x => ?_⟩
    have h := polynomial_remainder_theorem p r x
    rw [hroot, Int.add_zero] at h
    exact h
  · rintro ⟨q, hq⟩
    have h := hq r
    rw [Int.sub_self, Int.zero_mul] at h
    exact h

#print axioms evalHorner_eq_evalNaive
#print axioms evalHorner_polyMul
#print axioms synDivRem_eq_evalHorner
#print axioms polynomial_remainder_theorem
#print axioms polynomial_factor_theorem

end Algorithms.HornerSyntheticDivision
