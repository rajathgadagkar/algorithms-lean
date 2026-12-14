/-
  Theorem 37: Karatsuba Fast Multiplication — Algebraic Correctness & O(n^{log_2 3}) Bound
  (Anatoly Karatsuba 1960; Karatsuba & Ofman 1962)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.KaratsubaMultiplication

/-- Base-`B` splitting decomposition: `x = (x / B) * B + x % B`. -/
theorem base_split (B x : Nat) : (x / B) * B + x % B = x := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x B

/-! ### Part 1: Karatsuba's 3-Multiplication Algebraic Identity -/

/-- Karatsuba's 3-multiplication identity over `Int`. -/
theorem karatsuba_identity_int (B x₁ x₀ y₁ y₀ : Int) :
    let z₂ := x₁ * y₁
    let z₀ := x₀ * y₀
    let z₁ := (x₁ + x₀) * (y₁ + y₀) - z₂ - z₀
    z₂ * (B * B) + z₁ * B + z₀ = (x₁ * B + x₀) * (y₁ * B + y₀) := by
  simp only
  have hcross : (x₁ + x₀) * (y₁ + y₀) - x₁ * y₁ - x₀ * y₀ = x₁ * y₀ + x₀ * y₁ := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [hcross]
  rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : x₁ * y₁ * (B * B) = x₁ * B * (y₁ * B) := by
    calc
      x₁ * y₁ * (B * B) = x₁ * (y₁ * B * B) := by rw [Int.mul_assoc, Int.mul_assoc]
      _ = x₁ * (B * y₁ * B) := by rw [Int.mul_comm y₁ B]
      _ = x₁ * (B * (y₁ * B)) := by rw [Int.mul_assoc B y₁ B]
      _ = x₁ * B * (y₁ * B) := by rw [← Int.mul_assoc]
  have h2 : x₁ * y₀ * B = x₁ * B * y₀ := by
    rw [Int.mul_assoc, Int.mul_comm y₀ B, ← Int.mul_assoc]
  have h3 : x₀ * y₁ * B = x₀ * (y₁ * B) := by
    rw [Int.mul_assoc]
  rw [h1, h2, h3]
  omega

/-- No-underflow lemma over `Nat`: `x₁ * y₁ + x₀ * y₀ ≤ (x₁ + x₀) * (y₁ + y₀)`. -/
theorem karatsuba_middle_ge (x₁ x₀ y₁ y₀ : Nat) :
    x₁ * y₁ + x₀ * y₀ ≤ (x₁ + x₀) * (y₁ + y₀) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- Exact middle cross-term over `Nat`:
    `(x₁ + x₀) * (y₁ + y₀) - x₁ * y₁ - x₀ * y₀ = x₁ * y₀ + x₀ * y₁`. -/
theorem karatsuba_middle_eq (x₁ x₀ y₁ y₀ : Nat) :
    (x₁ + x₀) * (y₁ + y₀) - x₁ * y₁ - x₀ * y₀ = x₁ * y₀ + x₀ * y₁ := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- **Karatsuba's 3-Multiplication Identity over `Nat` (no underflow):**
    `z₂ * B² + z₁ * B + z₀ = (x₁ * B + x₀) * (y₁ * B + y₀)`. -/
theorem karatsuba_identity (B x₁ x₀ y₁ y₀ : Nat) :
    let z₂ := x₁ * y₁
    let z₀ := x₀ * y₀
    let z₁ := (x₁ + x₀) * (y₁ + y₀) - z₂ - z₀
    z₂ * (B * B) + z₁ * B + z₀ = (x₁ * B + x₀) * (y₁ * B + y₀) := by
  simp only
  rw [karatsuba_middle_eq]
  rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h1 : x₁ * y₁ * (B * B) = x₁ * B * (y₁ * B) := by
    calc
      x₁ * y₁ * (B * B) = x₁ * (y₁ * B * B) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = x₁ * (B * y₁ * B) := by rw [Nat.mul_comm y₁ B]
      _ = x₁ * (B * (y₁ * B)) := by rw [Nat.mul_assoc B y₁ B]
      _ = x₁ * B * (y₁ * B) := by rw [← Nat.mul_assoc]
  have h2 : x₁ * y₀ * B = x₁ * B * y₀ := by
    rw [Nat.mul_assoc, Nat.mul_comm y₀ B, ← Nat.mul_assoc]
  have h3 : x₀ * y₁ * B = x₀ * (y₁ * B) := by
    rw [Nat.mul_assoc]
  rw [h1, h2, h3]
  omega

/-! ### Part 2: Recursive Karatsuba Algorithm & Correctness -/

/-- Recursive Karatsuba multiplication at recursion depth `k` (for `2^k`-bit/digit inputs,
    splitting at radix `B = 2 ^ (2 ^ k)` on step `k + 1`). -/
def karatsuba : Nat → Nat → Nat → Nat
  | 0, x, y => x * y
  | k + 1, x, y =>
    let B := 2 ^ (2 ^ k)
    let x₁ := x / B
    let x₀ := x % B
    let y₁ := y / B
    let y₀ := y % B
    let z₂ := karatsuba k x₁ y₁
    let z₀ := karatsuba k x₀ y₀
    let z₁ := karatsuba k (x₁ + x₀) (y₁ + y₀) - z₂ - z₀
    z₂ * (B * B) + z₁ * B + z₀

/-- **Correctness of Recursive Karatsuba Multiplication:**
    For all recursion depths `k` and all `x, y : Nat`, `karatsuba k x y = x * y`. -/
theorem karatsuba_correct (k x y : Nat) : karatsuba k x y = x * y := by
  induction k generalizing x y with
  | zero =>
    rfl
  | succ k ih =>
    simp only [karatsuba, ih]
    rw [karatsuba_identity, base_split, base_split]

/-! ### Part 3: Sub-Quadratic Multiplication Complexity (`3^k` vs `4^k`) -/

/-- Exact number of base-case (single-word) multiplications performed by `karatsuba k`:
    `T(0) = 1`, `T(k + 1) = 3 * T(k)`. -/
def karatsubaMults : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * karatsubaMults k

/-- Exact number of base-case multiplications performed by naive divide-and-conquer
    (schoolbook) multiplication: `S(0) = 1`, `S(k + 1) = 4 * S(k)`. -/
def schoolbookMults : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * schoolbookMults k

/-- Closed-form count: `karatsubaMults k = 3 ^ k` (which equals `n^{log_2 3}` for `n = 2^k`). -/
theorem karatsubaMults_eq (k : Nat) : karatsubaMults k = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [karatsubaMults, ih, Nat.pow_succ']

/-- Closed-form count: `schoolbookMults k = 4 ^ k = (2 ^ k) ^ 2 = n ^ 2`. -/
theorem schoolbookMults_eq (k : Nat) : schoolbookMults k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [schoolbookMults, ih, Nat.pow_succ']

/-- `4 ^ k = (2 ^ k) ^ 2` (quadratic cost for `n = 2 ^ k`). -/
theorem four_pow_eq_two_pow_sq (k : Nat) : 4 ^ k = (2 ^ k) ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ', ih, Nat.pow_two, Nat.pow_two, Nat.pow_succ']
    calc
      4 * (2 ^ k * 2 ^ k) = 2 * 2 * (2 ^ k * 2 ^ k) := rfl
      _ = 2 * (2 * (2 ^ k * 2 ^ k)) := by rw [Nat.mul_assoc]
      _ = 2 * (2 ^ k * (2 * 2 ^ k)) := by rw [Nat.mul_left_comm 2 (2 ^ k) (2 ^ k)]
      _ = 2 * 2 ^ k * (2 * 2 ^ k) := by rw [← Nat.mul_assoc]

/-- Strict sub-quadraticity: `3 ^ k < 4 ^ k` for all `k ≥ 1`. -/
theorem three_pow_lt_four_pow (k : Nat) (hk : 1 ≤ k) : 3 ^ k < 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hprev : 3 ^ (m + 1) < 4 ^ (m + 1) := ih (Nat.succ_le_succ (Nat.zero_le m))
      have h1 : 3 * 3 ^ (m + 1) < 3 * 4 ^ (m + 1) :=
        Nat.mul_lt_mul_of_pos_left hprev (by decide)
      have h2 : 3 * 4 ^ (m + 1) ≤ 4 * 4 ^ (m + 1) :=
        Nat.mul_le_mul_right _ (by decide)
      rw [Nat.pow_succ' (m := 3), Nat.pow_succ' (m := 4)]
      exact Nat.lt_of_lt_of_le h1 h2

/-- **Karatsuba Strictly Beats Quadratic Multiplication:**
    For every `k ≥ 1` (input size `n = 2 ^ k ≥ 2`),
    `karatsubaMults k = 3 ^ k < 4 ^ k = (2 ^ k) ^ 2 = schoolbookMults k`. -/
theorem karatsuba_strictly_subquadratic (k : Nat) (hk : 1 ≤ k) :
    karatsubaMults k < schoolbookMults k ∧ karatsubaMults k < (2 ^ k) ^ 2 := by
  rw [karatsubaMults_eq, schoolbookMults_eq, ← four_pow_eq_two_pow_sq]
  have h := three_pow_lt_four_pow k hk
  exact ⟨h, h⟩

end Algorithms.KaratsubaMultiplication

#print axioms Algorithms.KaratsubaMultiplication.karatsuba_identity_int
#print axioms Algorithms.KaratsubaMultiplication.karatsuba_identity
#print axioms Algorithms.KaratsubaMultiplication.karatsuba_correct
#print axioms Algorithms.KaratsubaMultiplication.karatsubaMults_eq
#print axioms Algorithms.KaratsubaMultiplication.three_pow_lt_four_pow
#print axioms Algorithms.KaratsubaMultiplication.karatsuba_strictly_subquadratic
