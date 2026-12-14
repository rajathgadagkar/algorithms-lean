/-
  Theorem 24: Euclidean & Extended Euclidean Algorithm — GCD, Bézout's Identity & Lamé's Bound
  (Euclid ~300 BCE, Lamé 1844)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.EuclidGcdExtended

/-- Standard Euclidean algorithm computing the greatest common divisor of two natural numbers. -/
def euclidGcd (a b : Nat) : Nat :=
  if h : b = 0 then
    a
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    euclidGcd b (a % b)
termination_by b

/-- Extended Euclidean algorithm returning `(g, x, y)` such that
    `g = euclidGcd a b` and `(a : Int) * x + (b : Int) * y = (g : Int)`. -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, x', y') := extGcd b (a % b)
    (g, y', x' - ((a / b : Nat) : Int) * y')
termination_by b

/-- Step counter for the Euclidean algorithm: number of remainder steps until `b = 0`. -/
def euclidSteps (a b : Nat) : Nat :=
  if h : b = 0 then
    0
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    1 + euclidSteps b (a % b)
termination_by b

/-- Fibonacci sequence: `fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib (n + 1) + fib n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-! ### Unfolding Lemmas -/

theorem euclidGcd_zero (a : Nat) : euclidGcd a 0 = a := by
  rw [euclidGcd]
  simp

theorem euclidGcd_pos (a b : Nat) (hb : b ≠ 0) :
    euclidGcd a b = euclidGcd b (a % b) := by
  rw [euclidGcd]
  simp [hb]

theorem extGcd_zero (a : Nat) : extGcd a 0 = (a, 1, 0) := by
  rw [extGcd]
  simp

theorem extGcd_pos (a b : Nat) (hb : b ≠ 0) :
    extGcd a b =
      let r := extGcd b (a % b)
      (r.1, r.2.2, r.2.1 - ((a / b : Nat) : Int) * r.2.2) := by
  rw [extGcd]
  simp [hb]

theorem euclidSteps_zero (a : Nat) : euclidSteps a 0 = 0 := by
  rw [euclidSteps]
  simp

theorem euclidSteps_pos (a b : Nat) (hb : b ≠ 0) :
    euclidSteps a b = 1 + euclidSteps b (a % b) := by
  rw [euclidSteps]
  simp [hb]

/-! ### Part 1: Universal Property of GCD -/

/-- Divisibility helper: if `d ∣ b` and `d ∣ a % b`, then `d ∣ a`. -/
private theorem dvd_of_dvd_mod_left {d a b : Nat} (hb : d ∣ b) (hmod : d ∣ a % b) : d ∣ a := by
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  rw [← hdiv]
  exact Nat.dvd_add (Nat.dvd_trans hb (Nat.dvd_mul_right b (a / b))) hmod

/-- Divisibility helper: if `d ∣ a` and `d ∣ b`, then `d ∣ a % b`. -/
private theorem dvd_mod_of_dvd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a % b := by
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have h1 : d ∣ b * (a / b) := Nat.dvd_trans hb (Nat.dvd_mul_right b (a / b))
  exact (Nat.dvd_add_right h1).mp (hdiv.symm ▸ ha)

/-- `euclidGcd a b` divides both `a` and `b`. -/
theorem euclidGcd_dvd (a b : Nat) : euclidGcd a b ∣ a ∧ euclidGcd a b ∣ b := by
  by_cases hb : b = 0
  · subst hb
    rw [euclidGcd_zero]
    exact ⟨Nat.dvd_refl a, Nat.dvd_zero a⟩
  · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := euclidGcd_dvd b (a % b)
    rw [euclidGcd_pos a b hb]
    exact ⟨dvd_of_dvd_mod_left ih.1 ih.2, ih.1⟩
termination_by b

theorem euclidGcd_dvd_left (a b : Nat) : euclidGcd a b ∣ a :=
  (euclidGcd_dvd a b).1

theorem euclidGcd_dvd_right (a b : Nat) : euclidGcd a b ∣ b :=
  (euclidGcd_dvd a b).2

/-- Every common divisor of `a` and `b` divides `euclidGcd a b`. -/
theorem dvd_euclidGcd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ euclidGcd a b := by
  by_cases h0 : b = 0
  · subst h0
    rw [euclidGcd_zero]
    exact ha
  · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
    rw [euclidGcd_pos a b h0]
    exact dvd_euclidGcd hb (dvd_mod_of_dvd ha hb)
termination_by b

/-- Universal property of GCD: `d ∣ euclidGcd a b ↔ d ∣ a ∧ d ∣ b`. -/
theorem dvd_euclidGcd_iff (d a b : Nat) :
    d ∣ euclidGcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨Nat.dvd_trans h (euclidGcd_dvd_left a b), Nat.dvd_trans h (euclidGcd_dvd_right a b)⟩,
   fun ⟨ha, hb⟩ => dvd_euclidGcd ha hb⟩

/-! ### Part 2: Extended Euclidean Algorithm & Bézout's Identity -/

/-- The first component of `extGcd a b` equals `euclidGcd a b`. -/
theorem extGcd_fst (a b : Nat) : (extGcd a b).1 = euclidGcd a b := by
  by_cases hb : b = 0
  · subst hb
    rw [extGcd_zero, euclidGcd_zero]
  · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    rw [extGcd_pos a b hb, euclidGcd_pos a b hb]
    exact extGcd_fst b (a % b)
termination_by b

/-- Bézout's Identity: for `(g, x, y) = extGcd a b`, we have `a * x + b * y = g` in `Int`. -/
theorem bezout_identity (a b : Nat) :
    (a : Int) * (extGcd a b).2.1 + (b : Int) * (extGcd a b).2.2 = ((extGcd a b).1 : Int) := by
  by_cases hb : b = 0
  · subst hb
    rw [extGcd_zero]
    simp
  · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := bezout_identity b (a % b)
    rw [extGcd_pos a b hb]
    dsimp only at ih ⊢
    generalize (extGcd b (a % b)).2.1 = x' at ih ⊢
    generalize (extGcd b (a % b)).2.2 = y' at ih ⊢
    have hdiv_nat : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hdiv_int : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
      have h := congrArg (fun n : Nat => (n : Int)) hdiv_nat
      simpa [Int.natCast_add, Int.natCast_mul] using h
    have hmod_int : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
      omega
    rw [hmod_int] at ih
    have halg :
        (a : Int) * y' + (b : Int) * (x' - ((a / b : Nat) : Int) * y') =
        (b : Int) * x' + ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * y' := by
      rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
      omega
    rw [halg]
    exact ih
termination_by b

/-- Combined Extended Euclidean correctness theorem: `extGcd a b` returns `g = euclidGcd a b`
    together with integer Bézout coefficients `x, y` satisfying `a * x + b * y = g`. -/
theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 = euclidGcd a b ∧
    (a : Int) * (extGcd a b).2.1 + (b : Int) * (extGcd a b).2.2 = ((euclidGcd a b) : Int) := by
  have hfst := extGcd_fst a b
  have hbez := bezout_identity a b
  rw [hfst] at hbez
  exact ⟨hfst, hbez⟩

/-! ### Part 3: Lamé's Theorem (Fibonacci Lower Bound on Euclidean Steps) -/

/-- Strong form of Lamé's Theorem for `a > b > 0`:
    `a ≥ fib (euclidSteps a b + 2)` and `b ≥ fib (euclidSteps a b + 1)`. -/
theorem lame_strict (a b : Nat) (hab : a > b) (hb : b > 0) :
    a ≥ fib (euclidSteps a b + 2) ∧ b ≥ fib (euclidSteps a b + 1) := by
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hlt : a % b < b := Nat.mod_lt a hb
  by_cases hmod : a % b = 0
  · rw [euclidSteps_pos a b hb0, hmod, euclidSteps_zero]
    change a ≥ fib 3 ∧ b ≥ fib 2
    simp [fib]
    omega
  · have hmod_pos : a % b > 0 := Nat.pos_of_ne_zero hmod
    have ih := lame_strict b (a % b) hlt hmod_pos
    rw [euclidSteps_pos a b hb0]
    generalize euclidSteps b (a % b) = k at ih ⊢
    have h1 : 1 + k + 1 = k + 2 := by omega
    have h2 : 1 + k + 2 = (k + 1) + 2 := by omega
    rw [h1, h2]
    have hfib : fib ((k + 1) + 2) = fib (k + 2) + fib (k + 1) := rfl
    rw [hfib]
    have hq : a / b ≥ 1 := Nat.div_pos (Nat.le_of_lt hab) hb
    have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hmul : b * (a / b) ≥ b := by
      calc b * (a / b) ≥ b * 1 := Nat.mul_le_mul_left b hq
        _ = b := Nat.mul_one b
    exact ⟨by omega, ih.1⟩
termination_by b

/-- Lamé's Theorem (1844): for `a ≥ b > 0`, `b ≥ fib (euclidSteps a b + 1)`. -/
theorem lame_bound (a b : Nat) (hab : a ≥ b) (hb : b > 0) :
    b ≥ fib (euclidSteps a b + 1) := by
  by_cases heq : a = b
  · rw [heq]
    have hb0 : b ≠ 0 := Nat.ne_of_gt hb
    rw [euclidSteps_pos b b hb0, Nat.mod_self, euclidSteps_zero]
    change b ≥ fib 2
    simp [fib]
    omega
  · exact (lame_strict a b (by omega) hb).2

/-- Exponential growth of Fibonacci numbers: `2 ^ n ≤ fib (2 * n + 1)`. -/
theorem fib_exp_lower_bound : ∀ n : Nat, 2 ^ n ≤ fib (2 * n + 1)
  | 0 => by simp [fib]
  | n + 1 => by
    have ih := fib_exp_lower_bound n
    have hmono : fib (2 * n) ≤ fib (2 * n + 1) := by
      cases n with
      | zero => simp [fib]
      | succ m =>
        have hstep : fib (2 * (m + 1) + 1) = fib (2 * (m + 1)) + fib (2 * m + 1) := rfl
        omega
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h1]
    have h2 : fib ((2 * n + 1) + 2) = fib (2 * n + 2) + fib (2 * n + 1) := rfl
    have h3 : fib (2 * n + 2) = fib (2 * n + 1) + fib (2 * n) := rfl
    rw [h2, h3, Nat.pow_succ]
    omega

/-- Monotonicity of Fibonacci numbers. -/
theorem fib_mono : ∀ {m k : Nat}, m ≤ k → fib m ≤ fib k := by
  intro m k hmk
  induction hmk with
  | refl => exact Nat.le_refl _
  | @step k' _ ih' =>
    cases k' with
    | zero => simp [fib] at ih' ⊢; omega
    | succ j =>
      change fib m ≤ fib (j + 2)
      have hrec : fib (j + 2) = fib (j + 1) + fib j := rfl
      omega

/-- Consequence of Lamé's Theorem: `2 ^ (euclidSteps a b / 2) ≤ b` for `a ≥ b > 0`,
    directly establishing the `O(log b)` step bound. -/
theorem euclidSteps_log_bound (a b : Nat) (hab : a ≥ b) (hb : b > 0) :
    2 ^ (euclidSteps a b / 2) ≤ b := by
  have hlame := lame_bound a b hab hb
  have hexp := fib_exp_lower_bound (euclidSteps a b / 2)
  have hle : 2 * (euclidSteps a b / 2) + 1 ≤ euclidSteps a b + 1 := by omega
  exact Nat.le_trans hexp (Nat.le_trans (fib_mono hle) hlame)

#print axioms euclidGcd_dvd
#print axioms dvd_euclidGcd_iff
#print axioms bezout_identity
#print axioms extGcd_spec
#print axioms lame_strict
#print axioms lame_bound
#print axioms euclidSteps_log_bound

end Algorithms.EuclidGcdExtended
