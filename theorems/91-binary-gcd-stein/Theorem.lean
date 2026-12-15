/-
  Theorem 91: Stein's Binary GCD Algorithm — Shift-Subtract Correctness
  Pure Lean 4 (v4.36.0), zero external dependencies.
-/

namespace Algorithms.BinaryGcdStein

/-- Stein's binary GCD algorithm using only parity tests, halving, doubling,
    and subtraction, terminating on `a + b`. -/
def steinGcd (a b : Nat) : Nat :=
  if a = 0 then b
  else if b = 0 then a
  else if a % 2 = 0 ∧ b % 2 = 0 then 2 * steinGcd (a / 2) (b / 2)
  else if a % 2 = 0 then steinGcd (a / 2) b
  else if b % 2 = 0 then steinGcd a (b / 2)
  else if a ≤ b then steinGcd a ((b - a) / 2)
  else steinGcd ((a - b) / 2) b
termination_by a + b

private theorem odd_dvd_of_dvd_two_mul {g a : Nat} (hodd : g % 2 = 1) (hdvd : g ∣ 2 * a) :
    g ∣ a := by
  rcases hdvd with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have hmul : (g * k) % 2 = 0 := by omega
    have hmod : (g * k) % 2 = ((g % 2) * (k % 2)) % 2 := Nat.mul_mod g k 2
    rw [hodd, Nat.one_mul] at hmod
    omega
  refine ⟨k / 2, ?_⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have h1 : 2 * a = 2 * (g * (k / 2)) := by
    calc 2 * a = g * k := hk
      _ = g * (2 * (k / 2)) := congrArg (g * ·) hk2
      _ = 2 * (g * (k / 2)) := by rw [Nat.mul_left_comm]
  omega

private theorem gcd_two_mul_two_mul (a b : Nat) :
    Nat.gcd (2 * a) (2 * b) = 2 * Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · have h2g : 2 ∣ Nat.gcd (2 * a) (2 * b) := Nat.dvd_gcd ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases h2g with ⟨m, hm⟩
    have hma : m ∣ a := by
      have h1 : 2 * m ∣ 2 * a := hm ▸ Nat.gcd_dvd_left (2 * a) (2 * b)
      rcases h1 with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.mul_assoc] at hk; omega⟩
    have hmb : m ∣ b := by
      have h1 : 2 * m ∣ 2 * b := hm ▸ Nat.gcd_dvd_right (2 * a) (2 * b)
      rcases h1 with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.mul_assoc] at hk; omega⟩
    have hmg : m ∣ Nat.gcd a b := Nat.dvd_gcd hma hmb
    rcases hmg with ⟨k, hk⟩
    exact ⟨k, by rw [hm, hk, Nat.mul_assoc]⟩
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left a b with ⟨k, hk⟩
      exact ⟨k, by calc 2 * a = 2 * (Nat.gcd a b * k) := congrArg (2 * ·) hk
                     _ = 2 * Nat.gcd a b * k := (Nat.mul_assoc 2 _ k).symm⟩
    · rcases Nat.gcd_dvd_right a b with ⟨k, hk⟩
      exact ⟨k, by calc 2 * b = 2 * (Nat.gcd a b * k) := congrArg (2 * ·) hk
                     _ = 2 * Nat.gcd a b * k := (Nat.mul_assoc 2 _ k).symm⟩

private theorem gcd_two_mul_odd_right {a b : Nat} (hb : b % 2 = 1) :
    Nat.gcd (2 * a) b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hgb : Nat.gcd (2 * a) b ∣ b := Nat.gcd_dvd_right (2 * a) b
      have hg_odd : Nat.gcd (2 * a) b % 2 = 1 := by
        rcases hgb with ⟨k, hk⟩
        have hmod : b % 2 = ((Nat.gcd (2 * a) b % 2) * (k % 2)) % 2 := by
          calc b % 2 = (Nat.gcd (2 * a) b * k) % 2 := congrArg (· % 2) hk
            _ = ((Nat.gcd (2 * a) b % 2) * (k % 2)) % 2 := Nat.mul_mod _ _ 2
        have h1 : ((Nat.gcd (2 * a) b % 2) * (k % 2)) % 2 = 1 := by omega
        by_cases h0 : Nat.gcd (2 * a) b % 2 = 0
        · rw [h0] at h1; simp at h1
        · omega
      exact odd_dvd_of_dvd_two_mul hg_odd (Nat.gcd_dvd_left (2 * a) b)
    · exact Nat.gcd_dvd_right (2 * a) b
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left a b with ⟨k, hk⟩
      exact ⟨2 * k, by calc 2 * a = 2 * (Nat.gcd a b * k) := congrArg (2 * ·) hk
                         _ = Nat.gcd a b * (2 * k) := Nat.mul_left_comm 2 _ k⟩
    · exact Nat.gcd_dvd_right a b

private theorem gcd_odd_left_two_mul {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a (2 * b) = Nat.gcd a b := by
  rw [Nat.gcd_comm, gcd_two_mul_odd_right ha, Nat.gcd_comm]

private theorem gcd_sub_right {a b : Nat} (hab : a ≤ b) :
    Nat.gcd a (b - a) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left a (b - a)
    · have hsum := Nat.dvd_add (Nat.gcd_dvd_left a (b - a)) (Nat.gcd_dvd_right a (b - a))
      have heq : a + (b - a) = b := by omega
      rwa [heq] at hsum
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left a b
    · exact Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)

private theorem gcd_sub_left {a b : Nat} (hba : b ≤ a) :
    Nat.gcd (a - b) b = Nat.gcd a b := by
  rw [Nat.gcd_comm, gcd_sub_right hba, Nat.gcd_comm]

private theorem steinGcd_eq_gcd_aux : ∀ n a b, a + b ≤ n → steinGcd a b = Nat.gcd a b
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    unfold steinGcd
    simp
  | n + 1, a, b, h => by
    unfold steinGcd
    split
    · rename_i ha0; rw [ha0, Nat.gcd_zero_left]
    · rename_i ha0
      split
      · rename_i hb0; rw [hb0, Nat.gcd_zero_right]
      · rename_i hb0
        split
        · rename_i heven
          have hlt : a / 2 + b / 2 ≤ n := by omega
          rw [steinGcd_eq_gcd_aux n (a / 2) (b / 2) hlt]
          have ha2 : 2 * (a / 2) = a := by omega
          have hb2 : 2 * (b / 2) = b := by omega
          rw [← gcd_two_mul_two_mul, ha2, hb2]
        · rename_i heven
          split
          · rename_i hae
            have hlt : a / 2 + b ≤ n := by omega
            rw [steinGcd_eq_gcd_aux n (a / 2) b hlt]
            have hbo : b % 2 = 1 := by omega
            have ha2 : 2 * (a / 2) = a := by omega
            rw [← gcd_two_mul_odd_right hbo, ha2]
          · rename_i hae
            split
            · rename_i hbe
              have hlt : a + b / 2 ≤ n := by omega
              rw [steinGcd_eq_gcd_aux n a (b / 2) hlt]
              have hao : a % 2 = 1 := by omega
              have hb2 : 2 * (b / 2) = b := by omega
              rw [← gcd_odd_left_two_mul hao, hb2]
            · rename_i hbe
              have hao : a % 2 = 1 := by omega
              have hbo : b % 2 = 1 := by omega
              split
              · rename_i hab
                have hlt : a + (b - a) / 2 ≤ n := by omega
                rw [steinGcd_eq_gcd_aux n a ((b - a) / 2) hlt]
                have hsub : 2 * ((b - a) / 2) = b - a := by omega
                rw [← gcd_odd_left_two_mul hao, hsub, gcd_sub_right hab]
              · rename_i hab
                have hlt : (a - b) / 2 + b ≤ n := by omega
                rw [steinGcd_eq_gcd_aux n ((a - b) / 2) b hlt]
                have hba : b ≤ a := by omega
                have hsub : 2 * ((a - b) / 2) = a - b := by omega
                rw [← gcd_two_mul_odd_right hbo, hsub, gcd_sub_left hba]

/-- Main Theorem 1: Stein's binary GCD agrees with `Nat.gcd` on all inputs. -/
theorem steinGcd_eq_gcd (a b : Nat) : steinGcd a b = Nat.gcd a b :=
  steinGcd_eq_gcd_aux (a + b) a b (Nat.le_refl _)

/-- Main Theorem 2a: `steinGcd a b` divides `a`. -/
theorem steinGcd_dvd_left (a b : Nat) : steinGcd a b ∣ a := by
  rw [steinGcd_eq_gcd]
  exact Nat.gcd_dvd_left a b

/-- Main Theorem 2b: `steinGcd a b` divides `b`. -/
theorem steinGcd_dvd_right (a b : Nat) : steinGcd a b ∣ b := by
  rw [steinGcd_eq_gcd]
  exact Nat.gcd_dvd_right a b

/-- Main Theorem 2c: Universal greatest-common-divisor property of `steinGcd`. -/
theorem dvd_steinGcd {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ steinGcd a b := by
  rw [steinGcd_eq_gcd]
  exact Nat.dvd_gcd ha hb

#print axioms steinGcd_eq_gcd
#print axioms steinGcd_dvd_left
#print axioms steinGcd_dvd_right
#print axioms dvd_steinGcd

end Algorithms.BinaryGcdStein
