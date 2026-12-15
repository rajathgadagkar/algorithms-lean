/-
  Theorem 93: Fast Matrix Exponentiation & Fast-Doubling Fibonacci (O(log n))
  Pure Lean 4 (v4.36.0), zero external dependencies.
-/

namespace Algorithms.FastFibonacciMatrixDoubling

/-- Standard Fibonacci sequence: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib (n + 1) + fib n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- 2 × 2 integer matrix. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

/-- 2 × 2 identity matrix. -/
def matId : Mat2 := ⟨1, 0, 0, 1⟩

/-- The Fibonacci Q-matrix `[[1, 1], [1, 0]]`. -/
def matQ : Mat2 := ⟨1, 1, 1, 0⟩

/-- 2 × 2 matrix multiplication. -/
def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a00 * N.a00 + M.a01 * N.a10,
   M.a00 * N.a01 + M.a01 * N.a11,
   M.a10 * N.a00 + M.a11 * N.a10,
   M.a10 * N.a01 + M.a11 * N.a11⟩

/-- Matrix exponentiation `M^n`. -/
def matPow (M : Mat2) : Nat → Mat2
  | 0 => matId
  | n + 1 => matMul (matPow M n) M

/-- Fast binary matrix exponentiation `M^n` in O(log n) multiplications. -/
def matPowFast (M : Mat2) (n : Nat) : Mat2 :=
  if n = 0 then matId
  else
    let half := matPowFast M (n / 2)
    let sq := matMul half half
    if n % 2 = 0 then sq else matMul sq M
termination_by n

/-- Determinant of a 2 × 2 integer matrix. -/
def det (M : Mat2) : Int :=
  M.a00 * M.a11 - M.a01 * M.a10

theorem matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem matMul_id_left (M : Mat2) : matMul matId M = M := by
  cases M; simp [matMul, matId]

theorem matMul_id_right (M : Mat2) : matMul M matId = M := by
  cases M; simp [matMul, matId]

theorem matPow_add (M : Mat2) (m n : Nat) :
    matPow M (m + n) = matMul (matPow M m) (matPow M n) := by
  induction n with
  | zero => simp [matPow, matMul_id_right]
  | succ k ih =>
    rw [Nat.add_succ, matPow, matPow, ih, matMul_assoc]

/-- Fast binary matrix exponentiation agrees with `matPow`. -/
theorem matPowFast_eq_matPow (M : Mat2) (n : Nat) :
    matPowFast M n = matPow M n := by
  unfold matPowFast
  split
  · rename_i h0; subst h0; rfl
  · rename_i hne
    have ih := matPowFast_eq_matPow M (n / 2)
    dsimp only
    rw [ih, ← matPow_add]
    split
    · rename_i heven
      have h2 : n / 2 + n / 2 = n := by omega
      rw [h2]
    · rename_i hodd
      have h2 : (n / 2 + n / 2).succ = n := by omega
      rw [← matPow, h2]
termination_by n

/-- Multiplicativity of the 2 × 2 determinant. -/
theorem det_matMul (M N : Mat2) : det (matMul M N) = det M * det N := by
  cases M with | mk a b c d =>
  cases N with | mk e f g h =>
  simp only [det, matMul]
  have h1 : (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
      (a * d - b * c) * (e * h - f * g) := by
    have p1 : (a * e + b * g) * (c * f + d * h) =
        a * e * (c * f) + a * e * (d * h) + (b * g * (c * f) + b * g * (d * h)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have p2 : (a * f + b * h) * (c * e + d * g) =
        a * f * (c * e) + a * f * (d * g) + (b * h * (c * e) + b * h * (d * g)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have p3 : (a * d - b * c) * (e * h - f * g) =
        a * d * (e * h) - a * d * (f * g) - (b * c * (e * h) - b * c * (f * g)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have eq1 : a * e * (c * f) = a * f * (c * e) := by
      calc a * e * (c * f) = a * (e * (c * f)) := Int.mul_assoc _ _ _
        _ = a * (c * (e * f)) := by rw [Int.mul_left_comm e c f]
        _ = a * (c * (f * e)) := by rw [Int.mul_comm e f]
        _ = a * (f * (c * e)) := by rw [Int.mul_left_comm c f e]
        _ = a * f * (c * e) := (Int.mul_assoc _ _ _).symm
    have eq2 : a * e * (d * h) = a * d * (e * h) := by
      calc a * e * (d * h) = a * (e * (d * h)) := Int.mul_assoc _ _ _
        _ = a * (d * (e * h)) := by rw [Int.mul_left_comm e d h]
        _ = a * d * (e * h) := (Int.mul_assoc _ _ _).symm
    have eq3 : b * g * (c * f) = b * c * (f * g) := by
      calc b * g * (c * f) = b * (g * (c * f)) := Int.mul_assoc _ _ _
        _ = b * (c * (g * f)) := by rw [Int.mul_left_comm g c f]
        _ = b * (c * (f * g)) := by rw [Int.mul_comm g f]
        _ = b * c * (f * g) := (Int.mul_assoc _ _ _).symm
    have eq4 : b * g * (d * h) = b * h * (d * g) := by
      calc b * g * (d * h) = b * (g * (d * h)) := Int.mul_assoc _ _ _
        _ = b * (d * (g * h)) := by rw [Int.mul_left_comm g d h]
        _ = b * (d * (h * g)) := by rw [Int.mul_comm g h]
        _ = b * (h * (d * g)) := by rw [Int.mul_left_comm d h g]
        _ = b * h * (d * g) := (Int.mul_assoc _ _ _).symm
    have eq5 : a * f * (d * g) = a * d * (f * g) := by
      calc a * f * (d * g) = a * (f * (d * g)) := Int.mul_assoc _ _ _
        _ = a * (d * (f * g)) := by rw [Int.mul_left_comm f d g]
        _ = a * d * (f * g) := (Int.mul_assoc _ _ _).symm
    have eq6 : b * h * (c * e) = b * c * (e * h) := by
      calc b * h * (c * e) = b * (h * (c * e)) := Int.mul_assoc _ _ _
        _ = b * (c * (h * e)) := by rw [Int.mul_left_comm h c e]
        _ = b * (c * (e * h)) := by rw [Int.mul_comm h e]
        _ = b * c * (e * h) := (Int.mul_assoc _ _ _).symm
    rw [p1, p2, p3, eq1, eq2, eq3, eq4, eq5, eq6]
    omega
  exact h1

theorem det_matPow (M : Mat2) (n : Nat) : det (matPow M n) = (det M) ^ n := by
  induction n with
  | zero => simp [matPow, det, matId]
  | succ k ih =>
    rw [matPow, det_matMul, ih, Int.pow_succ]

/-- Main Theorem 1 (Q-Matrix Theorem):
    `matPow matQ (n + 1)` has entries `[[fib (n + 2), fib (n + 1)], [fib (n + 1), fib n]]`. -/
theorem qMatrix_theorem (n : Nat) :
    matPow matQ (n + 1) =
      ⟨(fib (n + 2) : Int), (fib (n + 1) : Int), (fib (n + 1) : Int), (fib n : Int)⟩ := by
  induction n with
  | zero =>
    simp [matPow, matMul, matId, matQ, fib]
  | succ k ih =>
    rw [matPow, ih]
    simp only [matMul, matQ, fib, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Main Theorem 2 (Cassini's Identity):
    `fib (n + 2) * fib n - fib (n + 1)^2 = (-1)^(n + 1)`. -/
theorem cassini_identity (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) ^ 2 = (-1 : Int) ^ (n + 1) := by
  have hdet := det_matPow matQ (n + 1)
  rw [qMatrix_theorem n] at hdet
  have hq : det matQ = -1 := by decide
  rw [hq] at hdet
  simp only [det] at hdet
  have hsq : (fib (n + 1) : Int) ^ 2 = (fib (n + 1) : Int) * (fib (n + 1) : Int) := by
    rw [Int.pow_succ, Int.pow_one]
  rw [hsq]
  exact hdet

/-! ### Dijkstra's Fast-Doubling Algorithm & Logarithmic Step Bound -/

/-- Dijkstra's fast-doubling Fibonacci algorithm returning `(fib n, fib (n + 1))`. -/
def fastFib (n : Nat) : Nat × Nat :=
  if n = 0 then (0, 1)
  else
    let (a, b) := fastFib (n / 2)
    let c := a * (2 * b - a)
    let d := a * a + b * b
    if n % 2 = 0 then (c, d)
    else (d, c + d)
termination_by n

/-- Step counter (number of recursive calls) for `fastFib`. -/
def fastFibSteps (n : Nat) : Nat :=
  if n = 0 then 1
  else 1 + fastFibSteps (n / 2)
termination_by n

/-- Binary bit-length of a natural number `n`. -/
def bitLength (n : Nat) : Nat :=
  if n = 0 then 0
  else 1 + bitLength (n / 2)
termination_by n

private theorem fib_le_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => simp [fib]
  | succ k => simp [fib]

private theorem fib_add (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  have hall : ∀ t, fib (m + t + 1) = fib (m + 1) * fib (t + 1) + fib m * fib t ∧
                   fib (m + t + 2) = fib (m + 1) * fib (t + 2) + fib m * fib (t + 1) := by
    intro t
    induction t with
    | zero => simp [fib]
    | succ s ihs =>
      refine ⟨ihs.2, ?_⟩
      have hfib : fib (m + (s + 1) + 2) = fib (m + s + 2) + fib (m + s + 1) := by
        have heq : m + (s + 1) + 2 = (m + s + 1) + 2 := by omega
        rw [heq, fib]
      rw [hfib, ihs.2, ihs.1]
      have h1 : fib (m + 1) * fib (s + 1 + 2) = fib (m + 1) * fib (s + 2) + fib (m + 1) * fib (s + 1) := by
        rw [show fib (s + 1 + 2) = fib (s + 2) + fib (s + 1) from rfl, Nat.mul_add]
      have h2 : fib m * fib (s + 1 + 1) = fib m * fib (s + 1) + fib m * fib s := by
        rw [show fib (s + 1 + 1) = fib (s + 1) + fib s from rfl, Nat.mul_add]
      omega
  exact (hall n).1

private theorem fib_two_mul_add_one (k : Nat) :
    fib (2 * k + 1) = fib k * fib k + fib (k + 1) * fib (k + 1) := by
  have h := fib_add k k
  have heq : k + k + 1 = 2 * k + 1 := by omega
  rw [heq] at h
  omega

private theorem fib_two_mul (k : Nat) :
    fib (2 * k) = fib k * (2 * fib (k + 1) - fib k) := by
  cases k with
  | zero => simp [fib]
  | succ j =>
    have h := fib_add j (j + 1)
    have heq : j + (j + 1) + 1 = 2 * (j + 1) := by omega
    rw [heq] at h
    have hstep : fib (j + 2) = fib (j + 1) + fib j := rfl
    have hsub : 2 * fib (j + 2) - fib (j + 1) = fib (j + 2) + fib j := by omega
    rw [hsub, h, Nat.mul_add (fib (j + 1)), Nat.mul_comm (fib (j + 1)) (fib j)]

/-- Main Theorem 3a (Fast-Doubling Correctness):
    `fastFib n = (fib n, fib (n + 1))` for all `n`. -/
theorem fastFib_correct (n : Nat) : fastFib n = (fib n, fib (n + 1)) := by
  unfold fastFib
  split
  · rename_i h0; subst h0; rfl
  · rename_i hne
    have ih := fastFib_correct (n / 2)
    dsimp only
    rw [ih]
    split
    · rename_i heven
      have h2 : 2 * (n / 2) = n := by omega
      have hc : fib (n / 2) * (2 * fib (n / 2 + 1) - fib (n / 2)) = fib n := by
        rw [← fib_two_mul (n / 2), h2]
      have hd : fib (n / 2) * fib (n / 2) + fib (n / 2 + 1) * fib (n / 2 + 1) = fib (n + 1) := by
        rw [← fib_two_mul_add_one (n / 2), h2]
      exact Prod.ext hc hd
    · rename_i hodd
      have h2 : 2 * (n / 2) + 1 = n := by omega
      have hc : fib (n / 2) * (2 * fib (n / 2 + 1) - fib (n / 2)) = fib (2 * (n / 2)) :=
        (fib_two_mul (n / 2)).symm
      have hd : fib (n / 2) * fib (n / 2) + fib (n / 2 + 1) * fib (n / 2 + 1) = fib n := by
        rw [← fib_two_mul_add_one (n / 2), h2]
      have hcd : fib (n / 2) * (2 * fib (n / 2 + 1) - fib (n / 2)) +
          (fib (n / 2) * fib (n / 2) + fib (n / 2 + 1) * fib (n / 2 + 1)) = fib (n + 1) := by
        rw [hc, hd]
        have heq : n + 1 = 2 * (n / 2) + 2 := by omega
        rw [heq, fib, h2, Nat.add_comm]
      exact Prod.ext hd hcd
termination_by n

/-- Exact step count of `fastFib`. -/
theorem fastFibSteps_eq (n : Nat) : fastFibSteps n = bitLength n + 1 := by
  unfold fastFibSteps bitLength
  split
  · rfl
  · have ih := fastFibSteps_eq (n / 2)
    omega
termination_by n

/-- Main Theorem 3b (Logarithmic Step Bound):
    `fastFib` executes at most `bitLength n + 1` recursive steps. -/
theorem fastFibSteps_le (n : Nat) : fastFibSteps n ≤ bitLength n + 1 := by
  rw [fastFibSteps_eq]
  exact Nat.le_refl _

#print axioms matPowFast_eq_matPow
#print axioms qMatrix_theorem
#print axioms cassini_identity
#print axioms fastFib_correct
#print axioms fastFibSteps_le

end Algorithms.FastFibonacciMatrixDoubling
