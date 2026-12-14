/-
  Theorem 38: Exponentiation by Squaring — Correctness & O(log n) Multiplication Bound
  (Pingala ~200 BCE; Knuth, TAOCP Vol. 2)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.BinaryExponentiation

/-- Recursive binary exponentiation computing `a ^ n` by repeated squaring. -/
def fastPow (a n : Nat) : Nat :=
  if h : n = 0 then
    1
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let half := fastPow a (n / 2)
    if n % 2 = 0 then half * half else a * (half * half)
termination_by n

/-- Tail-recursive accumulator helper for iterative binary exponentiation. -/
def fastPowAux (acc base n : Nat) : Nat :=
  if h : n = 0 then
    acc
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let acc' := if n % 2 = 0 then acc else acc * base
    fastPowAux acc' (base * base) (n / 2)
termination_by n

/-- Iterative (tail-recursive) binary exponentiation computing `a ^ n`. -/
def fastPowIter (a n : Nat) : Nat :=
  fastPowAux 1 a n

/-- Modular binary exponentiation computing `(a ^ n) % m` while keeping intermediate values `< m`. -/
def modPow (a n m : Nat) : Nat :=
  if h : n = 0 then
    1 % m
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let half := modPow a (n / 2) m
    let sq := (half * half) % m
    if n % 2 = 0 then sq else ((a % m) * sq) % m
termination_by n

/-- Exact multiplication counter for `fastPow a n`:
    1 squaring when `n` is even, 1 squaring + 1 multiply when `n` is odd. -/
def fastPowMults (n : Nat) : Nat :=
  if h : n = 0 then
    0
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    (if n % 2 = 0 then 1 else 2) + fastPowMults (n / 2)
termination_by n

/-- Binary bit-length of `n`: `0` for `n = 0`, and `⌊log₂ n⌋ + 1` for `n ≥ 1`. -/
def bitLength (n : Nat) : Nat :=
  if h : n = 0 then
    0
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    1 + bitLength (n / 2)
termination_by n

/-! ### Helper Arithmetic Lemmas -/

private theorem pow_two_mul (a k : Nat) : a ^ (2 * k) = a ^ k * a ^ k := by
  rw [Nat.two_mul, Nat.pow_add]

private theorem sq_pow (a k : Nat) : (a * a) ^ k = a ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ', ih]
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, Nat.pow_succ, Nat.pow_succ]
    calc
      a * a * a ^ (2 * k) = a * (a * a ^ (2 * k)) := by rw [Nat.mul_assoc]
      _ = a * (a ^ (2 * k) * a) := by rw [Nat.mul_comm a (a ^ (2 * k))]
      _ = a ^ (2 * k) * a * a := by rw [Nat.mul_comm a (a ^ (2 * k) * a)]

/-! ### Part 1: Correctness of Recursive & Iterative Binary Exponentiation -/

/-- **Correctness of Recursive Binary Exponentiation:**
    `fastPow a n = a ^ n` for all `a, n : Nat`. -/
theorem fastPow_correct (a n : Nat) : fastPow a n = a ^ n := by
  rw [fastPow]
  split
  · next h =>
    subst h
    rfl
  · next h =>
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih : fastPow a (n / 2) = a ^ (n / 2) := fastPow_correct a (n / 2)
    simp only [ih]
    split
    · next heven =>
      have hn : 2 * (n / 2) = n := by omega
      rw [← pow_two_mul, hn]
    · next hodd =>
      have hn : (2 * (n / 2)).succ = n := by omega
      rw [← pow_two_mul, ← Nat.pow_succ', hn]
termination_by n

/-- Loop invariant for tail-recursive binary exponentiation:
    `fastPowAux acc base n = acc * base ^ n`. -/
theorem fastPowAux_correct (acc base n : Nat) :
    fastPowAux acc base n = acc * base ^ n := by
  rw [fastPowAux]
  split
  · next h =>
    subst h
    simp
  · next h =>
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih := fastPowAux_correct (if n % 2 = 0 then acc else acc * base) (base * base) (n / 2)
    rw [ih, sq_pow]
    split
    · next heven =>
      have hn : 2 * (n / 2) = n := by omega
      rw [hn]
    · next hodd =>
      have hn : (2 * (n / 2)).succ = n := by omega
      rw [Nat.mul_assoc, ← Nat.pow_succ', hn]
termination_by n

/-- **Correctness of Iterative (Tail-Recursive) Binary Exponentiation:**
    `fastPowIter a n = a ^ n` for all `a, n : Nat`. -/
theorem fastPowIter_correct (a n : Nat) : fastPowIter a n = a ^ n := by
  unfold fastPowIter
  rw [fastPowAux_correct, Nat.one_mul]

/-! ### Part 2: Correctness of Modular Exponentiation -/

/-- **Correctness of Modular Binary Exponentiation:**
    `modPow a n m = (a ^ n) % m` for all `a, n, m : Nat`. -/
theorem modPow_correct (a n m : Nat) : modPow a n m = (a ^ n) % m := by
  rw [modPow]
  split
  · next h =>
    subst h
    rfl
  · next h =>
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih : modPow a (n / 2) m = (a ^ (n / 2)) % m := modPow_correct a (n / 2) m
    simp only [ih]
    have hsq : (a ^ (n / 2) % m * (a ^ (n / 2) % m)) % m = (a ^ (2 * (n / 2))) % m := by
      rw [← Nat.mul_mod, ← pow_two_mul]
    rw [hsq]
    split
    · next heven =>
      have hn : 2 * (n / 2) = n := by omega
      rw [hn]
    · next hodd =>
      have hn : (2 * (n / 2)).succ = n := by omega
      rw [← Nat.mul_mod, ← Nat.pow_succ', hn]
termination_by n

/-! ### Part 3: O(log n) Multiplication Complexity Bound -/

/-- **Multiplication Count Upper Bound:**
    `fastPowMults n ≤ 2 * bitLength n` for all `n : Nat`. -/
theorem fastPowMults_le_two_bitLength (n : Nat) :
    fastPowMults n ≤ 2 * bitLength n := by
  rw [fastPowMults, bitLength]
  split
  · simp
  · next h =>
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih := fastPowMults_le_two_bitLength (n / 2)
    dsimp only
    split <;> omega
termination_by n

/-- **Bit-Length Lower Bound:**
    For every `n ≥ 1`, `2 ^ (bitLength n - 1) ≤ n` (so `bitLength n - 1 ≤ ⌊log₂ n⌋`). -/
theorem two_pow_bitLength_pred_le (n : Nat) (hn : 1 ≤ n) :
    2 ^ (bitLength n - 1) ≤ n := by
  rw [bitLength]
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  by_cases hhalf : n / 2 = 0
  · have hbl : bitLength (n / 2) = 0 := by
      rw [hhalf, bitLength]
      simp
    rw [hbl]
    simpa using hn
  · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
    have hpos : 1 ≤ n / 2 := by omega
    have ih := two_pow_bitLength_pred_le (n / 2) hpos
    have hblpos : 1 ≤ bitLength (n / 2) := by
      rw [bitLength]
      simp [hhalf]
    have hexp : 1 + bitLength (n / 2) - 1 = (bitLength (n / 2) - 1) + 1 := by omega
    rw [hexp, Nat.pow_succ']
    have hmul : 2 * 2 ^ (bitLength (n / 2) - 1) ≤ 2 * (n / 2) :=
      Nat.mul_le_mul_left 2 ih
    omega
termination_by n

/-- **Bit-Length Upper Bound:**
    For every `n : Nat`, `n < 2 ^ bitLength n`. -/
theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  rw [bitLength]
  split
  · next h =>
    subst h
    decide
  · next h =>
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih := lt_two_pow_bitLength (n / 2)
    have hexp : 1 + bitLength (n / 2) = bitLength (n / 2) + 1 := Nat.add_comm _ _
    rw [hexp, Nat.pow_succ']
    omega
termination_by n

/-- **Combined Logarithmic Multiplication Complexity Theorem:**
    For every `n ≥ 1`, `fastPowMults n ≤ 2 * bitLength n` and
    `2 ^ (bitLength n - 1) ≤ n < 2 ^ bitLength n` (i.e., `fastPowMults n ≤ 2 ⌊log₂ n⌋ + 2`). -/
theorem fastPow_log_bound (n : Nat) (hn : 1 ≤ n) :
    fastPowMults n ≤ 2 * bitLength n ∧
    2 ^ (bitLength n - 1) ≤ n ∧
    n < 2 ^ bitLength n :=
  ⟨fastPowMults_le_two_bitLength n, two_pow_bitLength_pred_le n hn, lt_two_pow_bitLength n⟩

end Algorithms.BinaryExponentiation

#print axioms Algorithms.BinaryExponentiation.fastPow_correct
#print axioms Algorithms.BinaryExponentiation.fastPowIter_correct
#print axioms Algorithms.BinaryExponentiation.modPow_correct
#print axioms Algorithms.BinaryExponentiation.fastPowMults_le_two_bitLength
#print axioms Algorithms.BinaryExponentiation.two_pow_bitLength_pred_le
#print axioms Algorithms.BinaryExponentiation.fastPow_log_bound
