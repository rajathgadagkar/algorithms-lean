/-
  Theorem 52: Strassen's Matrix Multiplication — 7-Product Identity & O(n^{log_2 7}) Bound
  (Volker Strassen, 1969, "Gaussian Elimination is not Optimal", Numerische Mathematik)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.StrassenMatrixMultiplication

/-- Recursive `2^k × 2^k` integer matrices represented as quadtrees of blocks. -/
inductive Mat : Nat → Type
  | scalar : Int → Mat 0
  | block : {k : Nat} → Mat k → Mat k → Mat k → Mat k → Mat (k + 1)

/-- Pointwise matrix addition on `2^k × 2^k` matrices. -/
def matAdd : {k : Nat} → Mat k → Mat k → Mat k
  | 0, .scalar x, .scalar y => .scalar (x + y)
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22 =>
      .block (matAdd a11 b11) (matAdd a12 b12) (matAdd a21 b21) (matAdd a22 b22)

/-- Pointwise matrix subtraction on `2^k × 2^k` matrices. -/
def matSub : {k : Nat} → Mat k → Mat k → Mat k
  | 0, .scalar x, .scalar y => .scalar (x - y)
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22 =>
      .block (matSub a11 b11) (matSub a12 b12) (matSub a21 b21) (matSub a22 b22)

/-- Standard recursive `8`-product block matrix multiplication. -/
def matMul : {k : Nat} → Mat k → Mat k → Mat k
  | 0, .scalar x, .scalar y => .scalar (x * y)
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22 =>
      .block
        (matAdd (matMul a11 b11) (matMul a12 b21))
        (matAdd (matMul a11 b12) (matMul a12 b22))
        (matAdd (matMul a21 b11) (matMul a22 b21))
        (matAdd (matMul a21 b12) (matMul a22 b22))

/-- Strassen's `7`-product recursive block matrix multiplication (1969). -/
def strassen : {k : Nat} → Mat k → Mat k → Mat k
  | 0, .scalar x, .scalar y => .scalar (x * y)
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22 =>
      let m1 := strassen (matAdd a11 a22) (matAdd b11 b22)
      let m2 := strassen (matAdd a21 a22) b11
      let m3 := strassen a11 (matSub b12 b22)
      let m4 := strassen a22 (matSub b21 b11)
      let m5 := strassen (matAdd a11 a12) b22
      let m6 := strassen (matSub a21 a11) (matAdd b11 b12)
      let m7 := strassen (matSub a12 a22) (matAdd b21 b22)
      let c11 := matAdd (matSub (matAdd m1 m4) m5) m7
      let c12 := matAdd m3 m5
      let c21 := matAdd m2 m4
      let c22 := matAdd (matAdd (matSub m1 m2) m3) m6
      .block c11 c12 c21 c22

/-- Number of scalar multiplications performed by `strassen` on `2^k × 2^k` matrices. -/
def strassenMults : Nat → Nat
  | 0 => 1
  | k + 1 => 7 * strassenMults k

/-- Number of scalar multiplications performed by standard `matMul` on `2^k × 2^k` matrices. -/
def standardMults : Nat → Nat
  | 0 => 1
  | k + 1 => 8 * standardMults k

/-! ### Entrywise Evaluation & Additive Extensionality -/

/-- Entrywise evaluation of a `2^k × 2^k` matrix using binary coordinates. -/
def eval : {k : Nat} → Mat k → Nat → Nat → Int
  | 0, .scalar x, _, _ => x
  | _ + 1, .block a11 a12 a21 a22, i, j =>
      match i % 2, j % 2 with
      | 0, 0 => eval a11 (i / 2) (j / 2)
      | 0, _ => eval a12 (i / 2) (j / 2)
      | _, 0 => eval a21 (i / 2) (j / 2)
      | _, _ => eval a22 (i / 2) (j / 2)

private theorem mat_ext : ∀ {k : Nat} {A B : Mat k}, (∀ i j, eval A i j = eval B i j) → A = B
  | 0, .scalar x, .scalar y, h => by
      have h0 := h 0 0
      simp only [eval] at h0
      rw [h0]
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, h => by
      have h11 : a11 = b11 := mat_ext fun i j => by
        have hij := h (2 * i) (2 * j)
        simpa [eval] using hij
      have h12 : a12 = b12 := mat_ext fun i j => by
        have hij := h (2 * i) (2 * j + 1)
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simpa [eval, hdiv] using hij
      have h21 : a21 = b21 := mat_ext fun i j => by
        have hij := h (2 * i + 1) (2 * j)
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simpa [eval, hdiv] using hij
      have h22 : a22 = b22 := mat_ext fun i j => by
        have hij := h (2 * i + 1) (2 * j + 1)
        have hdivi : (2 * i + 1) / 2 = i := by omega
        have hdivj : (2 * j + 1) / 2 = j := by omega
        simpa [eval, hdivi, hdivj] using hij
      rw [h11, h12, h21, h22]

private theorem eval_add : ∀ {k : Nat} (A B : Mat k) (i j : Nat),
    eval (matAdd A B) i j = eval A i j + eval B i j
  | 0, .scalar _, .scalar _, _, _ => rfl
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, i, j => by
      simp only [matAdd, eval]
      cases i % 2 <;> cases j % 2 <;> exact eval_add _ _ _ _

private theorem eval_sub : ∀ {k : Nat} (A B : Mat k) (i j : Nat),
    eval (matSub A B) i j = eval A i j - eval B i j
  | 0, .scalar _, .scalar _, _, _ => rfl
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, i, j => by
      simp only [matSub, eval]
      cases i % 2 <;> cases j % 2 <;> exact eval_sub _ _ _ _

/-! ### Distributivity of Matrix Multiplication over Addition and Subtraction -/

/-- Left distributivity: `A * (B + C) = A * B + A * C`. -/
theorem matMul_add_left : ∀ {k : Nat} (A B C : Mat k),
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C)
  | 0, .scalar x, .scalar y, .scalar z => by
      simp only [matMul, matAdd, Int.mul_add]
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, .block c11 c12 c21 c22 => by
      simp only [matMul, matAdd, matMul_add_left]
      congr 1 <;> (apply mat_ext; intro i j; simp only [eval_add]; omega)

/-- Right distributivity: `(A + B) * C = A * C + B * C`. -/
theorem matMul_add_right : ∀ {k : Nat} (A B C : Mat k),
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C)
  | 0, .scalar x, .scalar y, .scalar z => by
      simp only [matMul, matAdd, Int.add_mul]
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, .block c11 c12 c21 c22 => by
      simp only [matMul, matAdd, matMul_add_right]
      congr 1 <;> (apply mat_ext; intro i j; simp only [eval_add]; omega)

/-- Left distributivity over subtraction: `A * (B - C) = A * B - A * C`. -/
theorem matMul_sub_left : ∀ {k : Nat} (A B C : Mat k),
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C)
  | 0, .scalar x, .scalar y, .scalar z => by
      simp only [matMul, matSub, Int.mul_sub]
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, .block c11 c12 c21 c22 => by
      simp only [matMul, matSub, matMul_sub_left]
      congr 1 <;> (apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega)

/-- Right distributivity over subtraction: `(A - B) * C = A * C - B * C`. -/
theorem matMul_sub_right : ∀ {k : Nat} (A B C : Mat k),
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C)
  | 0, .scalar x, .scalar y, .scalar z => by
      simp only [matMul, matSub, Int.sub_mul]
  | _ + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22, .block c11 c12 c21 c22 => by
      simp only [matMul, matSub, matMul_sub_right]
      congr 1 <;> (apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega)

/-! ### Main Theorems: Correctness & Sub-Cubic Complexity -/

/-- **Strassen's 7-Product Correctness Theorem:** For every `k` and every pair of
    `2^k × 2^k` integer matrices `A, B`, Strassen's algorithm computes the exact
    same matrix product as standard recursive block multiplication. -/
theorem strassen_correct : ∀ (k : Nat) (A B : Mat k), strassen A B = matMul A B
  | 0, .scalar _, .scalar _ => rfl
  | k + 1, .block a11 a12 a21 a22, .block b11 b12 b21 b22 => by
      simp only [strassen, matMul, strassen_correct k]
      congr 1
      · simp only [matMul_add_left, matMul_add_right, matMul_sub_left, matMul_sub_right]
        apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega
      · simp only [matMul_add_right, matMul_sub_left]
        apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega
      · simp only [matMul_add_right, matMul_sub_left]
        apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega
      · simp only [matMul_add_left, matMul_add_right, matMul_sub_left, matMul_sub_right]
        apply mat_ext; intro i j; simp only [eval_add, eval_sub]; omega

/-- **Strassen Multiplication Count:** `strassen` performs exactly `7^k` scalar
    multiplications on `2^k × 2^k` matrices (`O(n^{log_2 7})`). -/
theorem strassenMults_eq : ∀ k : Nat, strassenMults k = 7 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [strassenMults, strassenMults_eq k, Nat.pow_succ, Nat.mul_comm]

/-- **Standard Multiplication Count:** `matMul` performs exactly `8^k = (2^k)^3`
    scalar multiplications on `2^k × 2^k` matrices (`O(n^3)`). -/
theorem standardMults_eq : ∀ k : Nat, standardMults k = 8 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [standardMults, standardMults_eq k, Nat.pow_succ, Nat.mul_comm]

/-- **Strictly Sub-Cubic Bound:** For every `k ≥ 1`, `7^k < 8^k`, i.e., Strassen's
    algorithm performs strictly fewer scalar multiplications than standard `O(n^3)`
    block multiplication for all `2^k × 2^k` matrices of size at least `2 × 2`. -/
theorem strassen_subcubic : ∀ k : Nat, 1 ≤ k → 7 ^ k < 8 ^ k
  | 0, h => by omega
  | 1, _ => by omega
  | k + 2, _ => by
      have ih : 7 ^ (k + 1) < 8 ^ (k + 1) := strassen_subcubic (k + 1) (by omega)
      have h1 : 7 ^ (k + 1) * 7 < 8 ^ (k + 1) * 7 :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      have h2 : 8 ^ (k + 1) * 7 < 8 ^ (k + 1) * 8 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      simpa only [Nat.pow_succ] using Nat.lt_trans h1 h2

end Algorithms.StrassenMatrixMultiplication

#print axioms Algorithms.StrassenMatrixMultiplication.matMul_add_left
#print axioms Algorithms.StrassenMatrixMultiplication.matMul_add_right
#print axioms Algorithms.StrassenMatrixMultiplication.strassen_correct
#print axioms Algorithms.StrassenMatrixMultiplication.strassenMults_eq
#print axioms Algorithms.StrassenMatrixMultiplication.standardMults_eq
#print axioms Algorithms.StrassenMatrixMultiplication.strassen_subcubic
