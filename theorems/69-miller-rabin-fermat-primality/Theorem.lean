namespace Algorithms.MillerRabinFermat

/-- Primality predicate on `Nat`: `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ### Extended Euclidean Algorithm, Bézout's Identity, and Euclid's Lemma -/

/-- Extended Euclidean algorithm returning Bézout coefficients `(x, y)` in `Int`. -/
def egcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let res := egcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

/-- Bézout's identity: `(egcd a b).1 * a + (egcd a b).2 * b = gcd a b`. -/
theorem egcd_spec (a b : Nat) :
    (egcd a b).1 * (a : Int) + (egcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold egcd
    split
    · rename_i hb
      subst hb
      simp
    · rename_i hb
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hrec := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv_nat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hdiv_int : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
        have hcast : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) :=
          congrArg (fun n : Nat => (n : Int)) hdiv_nat
        rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at hcast
        omega
      rw [hgcd, ← hrec, hdiv_int]
      dsimp only
      have hmul : ∀ (u v q A B : Int),
          v * A + (u - q * v) * B = u * B + v * (A - q * B) := by
        intro u v q A B
        have h1 : (u - q * v) * B = u * B - (q * v) * B := Int.sub_mul u (q * v) B
        have h2 : v * (A - q * B) = v * A - v * (q * B) := Int.mul_sub v A (q * B)
        have h3 : (q * v) * B = v * (q * B) := by
          rw [Int.mul_comm q v, Int.mul_assoc]
        omega
      exact hmul (egcd b (a % b)).1 (egcd b (a % b)).2 ((a / b : Nat) : Int) (a : Int) (b : Int)

theorem dvd_of_int_dvd_nat {p b : Nat} (h : (p : Int) ∣ (b : Int)) : p ∣ b := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have h1 : ((p * k.natAbs : Nat) : Int) = (b : Int) := by
    have hk_nonneg : (0 : Int) ≤ k ∨ p = 0 := by
      by_cases hp : p = 0
      · exact Or.inr hp
      · left
        by_cases hk0 : k ≥ 0
        · exact hk0
        · exfalso
          have hp_pos : (0 : Int) < (p : Int) := by omega
          have hk_neg : k < 0 := by omega
          have hneg : (p : Int) * k < 0 := Int.mul_neg_of_pos_of_neg hp_pos hk_neg
          omega
    cases hk_nonneg with
    | inl hk0 =>
      have habs : (k.natAbs : Int) = k := Int.natAbs_of_nonneg hk0
      rw [Int.natCast_mul, habs]
      exact hk.symm
    | inr hp0 =>
      subst hp0
      simp at hk ⊢
      omega
  exact Int.ofNat.inj h1.symm

/-- **Euclid's Lemma**: if a prime `p` divides `a * b`, then `p ∣ a` or `p ∣ b`. -/
theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgcd_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_eq_one : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hgcd_dvd_p with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
        exact hpa this
    have hbez := egcd_spec p a
    rw [hgcd_eq_one] at hbez
    rcases hdvd with ⟨q, hq⟩
    have hq_int : (a : Int) * (b : Int) = (p : Int) * (q : Int) := by
      rw [← Int.natCast_mul, hq, Int.natCast_mul]
    have hfactor : (b : Int) = (p : Int) * ((egcd p a).1 * (b : Int) + (egcd p a).2 * (q : Int)) := by
      calc (b : Int)
          = (1 : Int) * (b : Int) := (Int.one_mul _).symm
        _ = ((egcd p a).1 * (p : Int) + (egcd p a).2 * (a : Int)) * (b : Int) := by
            rw [show ((1 : Nat) : Int) = (1 : Int) from rfl] at hbez
            rw [← hbez]
        _ = (egcd p a).1 * (p : Int) * (b : Int) + (egcd p a).2 * (a : Int) * (b : Int) :=
            Int.add_mul _ _ _
        _ = (p : Int) * ((egcd p a).1 * (b : Int)) + (p : Int) * ((egcd p a).2 * (q : Int)) := by
            have h2 : (egcd p a).1 * (p : Int) * (b : Int) = (p : Int) * ((egcd p a).1 * (b : Int)) := by
              rw [Int.mul_comm (egcd p a).1 (p : Int), Int.mul_assoc]
            have h3 : (egcd p a).2 * (a : Int) * (b : Int) = (p : Int) * ((egcd p a).2 * (q : Int)) := by
              rw [Int.mul_assoc, hq_int, ← Int.mul_assoc,
                  Int.mul_comm (egcd p a).2 (p : Int), Int.mul_assoc]
            rw [h2, h3]
        _ = (p : Int) * ((egcd p a).1 * (b : Int) + (egcd p a).2 * (q : Int)) :=
            (Int.mul_add _ _ _).symm
    exact dvd_of_int_dvd_nat ⟨(egcd p a).1 * (b : Int) + (egcd p a).2 * (q : Int), hfactor⟩

/-! ### Binomial Coefficients, Freshman's Dream, and Fermat's Little Theorem -/

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          unfold choose
          rw [ih k' (by omega), ih (k' + 1) (by omega)]
    rw [choose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

theorem succ_mul_choose_eq :
    ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have hc1 : ∀ m, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        unfold choose
        rw [ih]
        have : choose m 0 = 1 := by cases m <;> rfl
        rw [this]
        omega
    rw [hc1 (n + 2)]
    have : choose (n + 1) 0 = 1 := rfl
    rw [this]
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq n k
    have h2 := succ_mul_choose_eq n (k + 1)
    change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (n + 2) * (choose n k + choose n (k + 1))
    have e1 : (k + 2) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) :=
      Nat.succ_mul (k + 1) (choose (n + 1) (k + 1))
    rw [Nat.mul_add, e1, h1, h2]
    have e2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [e2]
    have hmul : ∀ u v, (n + 1) * u + (u + v) + (n + 1) * v = (n + 2) * (u + v) := by
      intro u v
      have : (n + 2) * (u + v) = (n + 1) * (u + v) + (u + v) := Nat.succ_mul (n + 1) (u + v)
      rw [this, Nat.mul_add]
      omega
    exact hmul (choose n k) (choose n (k + 1))

/-- For prime `p` and `0 < k < p`, `p ∣ choose p k`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ n =>
    cases k with
    | zero => omega
    | succ m =>
      have hid := succ_mul_choose_eq n m
      have hdvd : (n + 1) ∣ (m + 1) * choose (n + 1) (m + 1) :=
        ⟨choose n m, hid⟩
      rcases euclid_lemma hp hdvd with hm | hc
      · exfalso
        rcases hm with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          have : (n + 1) * (q' + 1) ≥ n + 1 := Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos q')
          omega
      · exact hc

/-- Finite sum `∑_{k = 0}^{n - 1} f k`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_succ (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := rfl

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange]
    rw [sumRange_add f g n]
    omega

theorem sumRange_mul_right (f : Nat → Nat) (c : Nat) :
    ∀ n, sumRange f n * c = sumRange (fun k => f k * c) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, Nat.add_mul]
    rw [sumRange_mul_right f c n]

theorem sumRange_shift (f : Nat → Nat) :
    ∀ n, sumRange f (n + 1) = f 0 + sumRange (fun k => f (k + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    rw [sumRange_succ f (n + 1), sumRange_shift f n, sumRange_succ (fun k => f (k + 1)) n,
        Nat.add_assoc]

/-- Binomial theorem for `(a + 1) ^ n`. -/
theorem binomial_expansion (a : Nat) :
    ∀ n, (a + 1) ^ n = sumRange (fun k => choose n k * a ^ k) (n + 1)
  | 0 => by simp [sumRange, choose]
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, binomial_expansion a n]
    rw [sumRange_mul_right]
    have hmul_pow : ∀ k, choose n k * a ^ k * a = choose n k * a ^ (k + 1) := by
      intro k
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have h1 : sumRange (fun k => choose n k * a ^ k * a) (n + 1) =
        sumRange (fun k => choose n k * a ^ (k + 1)) (n + 1) := by
      congr 1
      funext k
      exact hmul_pow k
    rw [h1]
    rw [sumRange_succ (fun k => choose n k * a ^ (k + 1)) n]
    rw [sumRange_shift (fun k => choose n k * a ^ k) n]
    rw [sumRange_shift (fun k => choose (n + 1) k * a ^ k) (n + 1)]
    rw [sumRange_succ (fun k => choose (n + 1) (k + 1) * a ^ (k + 1)) n]
    have h0 : choose n 0 * a ^ 0 = choose (n + 1) 0 * a ^ 0 := by
      have c1 : choose n 0 = 1 := by cases n <;> rfl
      have c2 : choose (n + 1) 0 = 1 := rfl
      rw [c1, c2]
    have htop : choose n n * a ^ (n + 1) = choose (n + 1) (n + 1) * a ^ (n + 1) := by
      rw [choose_self n, choose_self (n + 1)]
    have hmid : sumRange (fun k => choose n k * a ^ (k + 1)) n +
        sumRange (fun k => choose n (k + 1) * a ^ (k + 1)) n =
        sumRange (fun k => choose (n + 1) (k + 1) * a ^ (k + 1)) n := by
      rw [← sumRange_add]
      congr 1
      funext k
      rw [← Nat.add_mul]
      rfl
    omega

theorem sumRange_dvd {p : Nat} {f : Nat → Nat} :
    ∀ n, (∀ k, k < n → p ∣ f k) → p ∣ sumRange f n
  | 0, _ => ⟨0, by simp [sumRange]⟩
  | n + 1, h => by
    simp only [sumRange]
    exact Nat.dvd_add (sumRange_dvd n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h n (Nat.lt_succ_self n))

/-- Freshman's Dream: `(a + 1) ^ p ≡ a ^ p + 1 (mod p)` for prime `p`. -/
theorem freshmans_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp2 : 2 ≤ p := hp.1
  rw [binomial_expansion a p]
  cases p with
  | zero => omega
  | succ n =>
    rw [sumRange_succ (fun k => choose (n + 1) k * a ^ k) (n + 1)]
    rw [sumRange_shift (fun k => choose (n + 1) k * a ^ k) n]
    have h0 : choose (n + 1) 0 * a ^ 0 = 1 := by simp [choose]
    have htop : choose (n + 1) (n + 1) * a ^ (n + 1) = a ^ (n + 1) := by
      rw [choose_self (n + 1), Nat.one_mul]
    rw [h0, htop]
    have hmid_dvd : (n + 1) ∣ sumRange (fun k => choose (n + 1) (k + 1) * a ^ (k + 1)) n := by
      apply sumRange_dvd
      intro k hk
      have hc : (n + 1) ∣ choose (n + 1) (k + 1) :=
        prime_dvd_choose hp (Nat.succ_pos k) (by omega)
      exact Nat.dvd_trans hc (Nat.dvd_mul_right _ _)
    rcases hmid_dvd with ⟨q, hq⟩
    rw [hq]
    have heq : 1 + (n + 1) * q + a ^ (n + 1) = (a ^ (n + 1) + 1) + (n + 1) * q := by omega
    rw [heq, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (additive form): `a ^ p % p = a % p` for prime `p`. -/
theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a ^ p) % p = a % p := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hp0)]
  | succ a ih =>
    rw [freshmans_dream hp a, Nat.add_mod, ih, ← Nat.add_mod]

/-- **Fermat's Little Theorem**:
    For every prime `p` and every `a` not divisible by `p`, `a ^ (p - 1) % p = 1`. -/
theorem fermat_little_theorem {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    (a ^ (p - 1)) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have ha_pos : 0 < a := by
    by_cases h : a = 0
    · subst h; exact absurd (Nat.dvd_zero p) hndvd
    · omega
  have hpow_pos : 0 < a ^ (p - 1) := Nat.pow_pos ha_pos
  have hfp : (a ^ p) % p = a % p := fermat_pow_mod hp a
  have hpow_split : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [show p = (p - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdvd_diff : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmul_sub : a * (a ^ (p - 1) - 1) = a ^ p - a := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_split]
    rw [hmul_sub]
    have hle : a ≤ a ^ p := by
      rw [hpow_split]
      exact Nat.le_mul_of_pos_right a hpow_pos
    have hmod_zero : (a ^ p - a) % p = 0 := by
      have h1 : a ^ p = p * (a ^ p / p) + a ^ p % p := (Nat.div_add_mod (a ^ p) p).symm
      have h2 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      have hdiv_le : a / p ≤ a ^ p / p := Nat.div_le_div_right hle
      have hdiff : a ^ p - a = p * (a ^ p / p - a / p) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hdiff, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod_zero
  rcases euclid_lemma hp hdvd_diff with hpa | hpow_dvd
  · exact absurd hpa hndvd
  · rcases hpow_dvd with ⟨q, hq⟩
    have hval : a ^ (p - 1) = 1 + p * q := by omega
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Part 1: Square Roots of Unity Modulo a Prime -/

/-- **Square Roots of Unity Mod Prime**:
    If `p` is prime and `(x * x) % p = 1 % p`, then `x % p = 1 % p` or `x % p = p - 1`. -/
theorem sqrt_one_mod_prime {p x : Nat} (hp : IsPrime p)
    (hsq : (x * x) % p = 1 % p) :
    x % p = 1 % p ∨ x % p = p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hsq ⊢
  let r := x % p
  have hr_lt : r < p := Nat.mod_lt x (by omega)
  have hrr : (r * r) % p = 1 := by
    have : (x * x) % p = ((x % p) * (x % p)) % p := Nat.mul_mod x x p
    rw [← this, hsq]
  have hr_pos : 0 < r := by
    by_cases h0 : r = 0
    · simp [h0] at hrr
    · omega
  have hdvd : p ∣ (r - 1) * (r + 1) := by
    have hid : (r - 1) * (r + 1) = r * r - 1 := by
      cases r with
      | zero => omega
      | succ k =>
        change k * (k + 2) = (k + 1) * (k + 1) - 1
        have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have : k * (k + 2) = k * k + 2 * k := by
          rw [Nat.mul_add, Nat.mul_comm k 2]
        omega
    rw [hid]
    have hmod_zero : (r * r - 1) % p = 0 := by
      have hdiv : r * r = p * (r * r / p) + r * r % p := (Nat.div_add_mod (r * r) p).symm
      rw [hrr] at hdiv
      have hdiff : r * r - 1 = p * (r * r / p) := by omega
      rw [hdiff, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod_zero
  rcases euclid_lemma hp hdvd with h1 | h2
  · left
    rcases h1 with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
      omega
  · right
    rcases h2 with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero => omega
      | succ q'' =>
        have hge : p * 2 ≤ p * (q'' + 1 + 1) := Nat.mul_le_mul_left p (by omega)
        omega

/-! ### Part 2: Miller–Rabin Strong Pseudoprime Soundness -/

/-- Base `a` passes the Miller–Rabin strong probable prime test for `(n, s, d)`
    where `n - 1 = 2^s * d`. -/
def MillerRabinPasses (n s d a : Nat) : Prop :=
  (a ^ d) % n = 1 ∨ ∃ r, r < s ∧ (a ^ (2 ^ r * d)) % n = n - 1

/-- Descent lemma: if `a ^ (2^s * d) ≡ 1 (mod p)` for prime `p`, then
    either `a ^ d ≡ 1 (mod p)` or some `r < s` satisfies `a ^ (2^r * d) ≡ p - 1 (mod p)`. -/
theorem miller_rabin_descent {p d a : Nat} (hp : IsPrime p) :
    ∀ s, (a ^ (2 ^ s * d)) % p = 1 → MillerRabinPasses p s d a
  | 0, h => by
    left
    simpa using h
  | s + 1, h => by
    have hp2 : 2 ≤ p := hp.1
    have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hsq_exp : 2 ^ (s + 1) * d = 2 ^ s * d + 2 ^ s * d := by
      rw [Nat.pow_succ]
      have : 2 ^ s * 2 * d = (2 ^ s * d) * 2 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 d, ← Nat.mul_assoc]
      omega
    have hsq : ((a ^ (2 ^ s * d)) * (a ^ (2 ^ s * d))) % p = 1 % p := by
      rw [← Nat.pow_add, ← hsq_exp, h, h1mod]
    rcases sqrt_one_mod_prime hp hsq with h1 | hneg1
    · rw [h1mod] at h1
      rcases miller_rabin_descent hp s h1 with hbase | ⟨r, hr, hhit⟩
      · exact Or.inl hbase
      · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hhit⟩
    · exact Or.inr ⟨s, Nat.lt_succ_self s, hneg1⟩

/-- **Miller–Rabin Soundness (Zero False Negatives)**:
    For every prime `p` with `p - 1 = 2^s * d` and every base `a` with `¬(p ∣ a)`,
    `a` passes the Miller–Rabin test:
    `a^d % p = 1 ∨ ∃ r < s, a^(2^r * d) % p = p - 1`. -/
theorem miller_rabin_sound {p s d a : Nat}
    (hp : IsPrime p) (hdecomp : p - 1 = 2 ^ s * d) (hndvd : ¬ p ∣ a) :
    MillerRabinPasses p s d a := by
  have hflt : (a ^ (p - 1)) % p = 1 := fermat_little_theorem hp hndvd
  rw [hdecomp] at hflt
  exact miller_rabin_descent hp s hflt

/-- **Compositeness Certificate**:
    Any base `a` with `¬(p ∣ a)` that fails the Miller–Rabin test certifies that `p` is not prime. -/
theorem miller_rabin_composite_cert {p s d a : Nat}
    (hdecomp : p - 1 = 2 ^ s * d) (hndvd : ¬ p ∣ a)
    (hfail : ¬ MillerRabinPasses p s d a) :
    ¬ IsPrime p :=
  fun hp => hfail (miller_rabin_sound hp hdecomp hndvd)

end Algorithms.MillerRabinFermat

#print axioms Algorithms.MillerRabinFermat.euclid_lemma
#print axioms Algorithms.MillerRabinFermat.fermat_little_theorem
#print axioms Algorithms.MillerRabinFermat.sqrt_one_mod_prime
#print axioms Algorithms.MillerRabinFermat.miller_rabin_sound
#print axioms Algorithms.MillerRabinFermat.miller_rabin_composite_cert
