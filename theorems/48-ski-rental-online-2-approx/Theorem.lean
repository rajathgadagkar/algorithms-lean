/-
  Theorem 48: Online Algorithms & Competitive Analysis:
  Ski Rental (2 - 1/B)-Competitive Bound
  (Karlin–Manasse–Rudolph–Sleator 1988)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.SkiRentalOnline

/-- Optimal offline cost for ski rental with buy cost `B` and horizon `T`:
    either rent all `T` days (cost `T`) or buy on day 1 (cost `B`). -/
def optCost (B T : Nat) : Nat :=
  min B T

/-- Cost of the deterministic threshold strategy that rents for the first `k - 1` days
    and buys on day `k` (if the season lasts at least `k` days). -/
def stratCost (B k T : Nat) : Nat :=
  if T < k then T else (k - 1) + B

/-- A general deterministic online strategy for ski rental:
    either buy on some day `k ≥ 1` (after renting `k - 1` days), or never buy. -/
inductive Strategy where
  | buyOnDay (k : Nat) (hk : 1 ≤ k) : Strategy
  | neverBuy : Strategy

/-- Cost incurred by a general deterministic online strategy over horizon `T`. -/
def evalStrategy (B : Nat) : Strategy → Nat → Nat
  | .buyOnDay k _, T => stratCost B k T
  | .neverBuy, T => T

/-! ### Basic Properties -/

theorem optCost_le_buy (B T : Nat) : optCost B T ≤ B :=
  Nat.min_le_left B T

theorem optCost_le_horizon (B T : Nat) : optCost B T ≤ T :=
  Nat.min_le_right B T

theorem optCost_le_stratCost (B k T : Nat) (_hk : 1 ≤ k) :
    optCost B T ≤ stratCost B k T := by
  unfold optCost stratCost
  split
  · exact Nat.min_le_right B T
  · have h1 : min B T ≤ B := Nat.min_le_left B T
    omega

/-! ### Part 1: Upper Bound — The Break-Even Algorithm (`k = B`) is `(2 - 1/B)`-Competitive -/

/-- **Upper Bound (Break-Even Strategy):**
    Renting for `B - 1` days and buying on day `B` achieves competitive ratio `2 - 1/B`:
    for every `B ≥ 1` and horizon `T ≥ 1`,
      `B * stratCost B B T ≤ (2 * B - 1) * optCost B T`. -/
theorem ski_rental_upper_bound (B T : Nat) (hB : 1 ≤ B) (_hT : 1 ≤ T) :
    B * stratCost B B T ≤ (2 * B - 1) * optCost B T := by
  unfold stratCost optCost
  by_cases hTB : T < B
  · simp only [hTB, ↓reduceIte]
    have hmin : min B T = T := Nat.min_eq_right (Nat.le_of_lt hTB)
    rw [hmin]
    have hle : B ≤ 2 * B - 1 := by omega
    exact Nat.mul_le_mul_right T hle
  · simp only [hTB, ↓reduceIte]
    have hmin : min B T = B := Nat.min_eq_left (Nat.le_of_not_lt hTB)
    rw [hmin]
    have heq : B - 1 + B = 2 * B - 1 := by omega
    rw [heq, Nat.mul_comm]
    exact Nat.le_refl _

/-- Tightness of the upper bound at `T = B`: equality holds in the `(2 - 1/B)` ratio. -/
theorem ski_rental_upper_bound_tight (B : Nat) (hB : 1 ≤ B) :
    B * stratCost B B B = (2 * B - 1) * optCost B B := by
  unfold stratCost optCost
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.min_self]
  have heq : B - 1 + B = 2 * B - 1 := by omega
  rw [heq, Nat.mul_comm]

/-! ### Part 2: Tight Deterministic Lower Bound -/

/-- Auxiliary algebraic identity for `k ≤ B`:
    `(2 * B - 1) * k ≤ B * (k - 1 + B)`. -/
private theorem lower_bound_arith_le {B k : Nat} (hB : 1 ≤ B) (hk : 1 ≤ k) (hle : k ≤ B) :
    (2 * B - 1) * k ≤ B * (k - 1 + B) := by
  -- Equivalent to `(B - 1) * (B - k) ≥ 0`
  have h1 : B * (k - 1 + B) = B * (k - 1) + B * B := Nat.mul_add B (k - 1) B
  have h2 : B * (k - 1) + B = B * k := by
    calc B * (k - 1) + B = B * (k - 1) + B * 1 := by rw [Nat.mul_one]
      _ = B * ((k - 1) + 1) := (Nat.mul_add B (k - 1) 1).symm
      _ = B * k := by congr 1; omega
  have h3 : (2 * B - 1) * k + k = (2 * B) * k := by
    calc (2 * B - 1) * k + k = (2 * B - 1) * k + 1 * k := by rw [Nat.one_mul]
      _ = ((2 * B - 1) + 1) * k := (Nat.add_mul (2 * B - 1) 1 k).symm
      _ = (2 * B) * k := by congr 1; omega
  have h4 : (2 * B) * k = B * k + B * k := by
    calc (2 * B) * k = (B + B) * k := by congr 1; omega
      _ = B * k + B * k := Nat.add_mul B B k
  have hBk : B * k ≤ B * B := Nat.mul_le_mul_left B hle
  have hB_le_BB : B ≤ B * B := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB
  have h5 : B * k + (B - 1) * (B - k) = B * B + k - B := by
    have hSub : B * (B - k) = B * B - B * k := Nat.mul_sub B B k
    have h1Sub : 1 * (B - k) = B - k := Nat.one_mul (B - k)
    have hDist : (B - 1) * (B - k) = B * (B - k) - (B - k) := by
      have := Nat.sub_mul B 1 (B - k)
      rw [h1Sub] at this
      exact this
    have hle2 : B - k ≤ B * (B - k) := by
      calc B - k = 1 * (B - k) := (Nat.one_mul _).symm
        _ ≤ B * (B - k) := Nat.mul_le_mul_right (B - k) hB
    rw [hDist, hSub] at *
    omega
  omega

/-- **Tight Deterministic Lower Bound (Threshold Strategies):**
    For EVERY buy cost `B ≥ 1` and EVERY deterministic threshold `k ≥ 1`,
    there exists an adversarial horizon `T ≥ 1` such that
      `B * stratCost B k T ≥ (2 * B - 1) * optCost B T`.
    Specifically, the adversary stops the season on day `T = k` right after the algorithm buys. -/
theorem ski_rental_lower_bound (B k : Nat) (hB : 1 ≤ B) (hk : 1 ≤ k) :
    ∃ T : Nat, 1 ≤ T ∧ B * stratCost B k T ≥ (2 * B - 1) * optCost B T := by
  refine ⟨k, hk, ?_⟩
  unfold stratCost optCost
  simp only [Nat.lt_irrefl, ↓reduceIte]
  by_cases hle : k ≤ B
  · have hmin : min B k = k := Nat.min_eq_right hle
    rw [hmin]
    exact lower_bound_arith_le hB hk hle
  · have hgt : B < k := Nat.lt_of_not_ge hle
    have hmin : min B k = B := Nat.min_eq_left (Nat.le_of_lt hgt)
    rw [hmin, Nat.mul_comm (2 * B - 1) B]
    have hge : 2 * B - 1 ≤ k - 1 + B := by omega
    exact Nat.mul_le_mul_left B hge

/-- **General Deterministic Lower Bound (including `neverBuy`):**
    For EVERY buy cost `B ≥ 1` and EVERY deterministic online strategy `s`,
    there exists an adversarial horizon `T ≥ 1` such that
      `B * evalStrategy B s T ≥ (2 * B - 1) * optCost B T`. -/
theorem ski_rental_general_lower_bound (B : Nat) (hB : 1 ≤ B) (s : Strategy) :
    ∃ T : Nat, 1 ≤ T ∧ B * evalStrategy B s T ≥ (2 * B - 1) * optCost B T := by
  cases s with
  | buyOnDay k hk =>
    exact ski_rental_lower_bound B k hB hk
  | neverBuy =>
    refine ⟨2 * B, by omega, ?_⟩
    unfold evalStrategy optCost
    have hmin : min B (2 * B) = B := Nat.min_eq_left (by omega)
    rw [hmin, Nat.mul_comm (2 * B - 1) B]
    have hle : 2 * B - 1 ≤ 2 * B := by omega
    exact Nat.mul_le_mul_left B hle

/-- **Uniqueness of the Optimal Threshold (`B ≥ 2`):**
    For any `B ≥ 2` and any threshold `k ≥ 1` with `k ≠ B`, there exists an adversarial
    horizon `T ≥ 1` where the ratio is strictly worse than `2 - 1/B`. -/
theorem ski_rental_strict_suboptimal (B k : Nat) (hB : 2 ≤ B) (hk : 1 ≤ k) (hne : k ≠ B) :
    ∃ T : Nat, 1 ≤ T ∧ B * stratCost B k T > (2 * B - 1) * optCost B T := by
  refine ⟨k, hk, ?_⟩
  unfold stratCost optCost
  simp only [Nat.lt_irrefl, ↓reduceIte]
  by_cases hlt : k < B
  · have hmin : min B k = k := Nat.min_eq_right (Nat.le_of_lt hlt)
    rw [hmin]
    -- Show `(2 * B - 1) * k < B * (k - 1 + B)` via `(B - 1) * (B - k) ≥ 1`
    have h1 : B * (k - 1 + B) = B * (k - 1) + B * B := Nat.mul_add B (k - 1) B
    have h2 : B * (k - 1) + B = B * k := by
      calc B * (k - 1) + B = B * (k - 1) + B * 1 := by rw [Nat.mul_one]
        _ = B * ((k - 1) + 1) := (Nat.mul_add B (k - 1) 1).symm
        _ = B * k := by congr 1; omega
    have h3 : (2 * B - 1) * k + k = B * k + B * k := by
      calc (2 * B - 1) * k + k = (2 * B - 1) * k + 1 * k := by rw [Nat.one_mul]
        _ = ((2 * B - 1) + 1) * k := (Nat.add_mul (2 * B - 1) 1 k).symm
        _ = (B + B) * k := by congr 1; omega
        _ = B * k + B * k := Nat.add_mul B B k
    have hpos : 1 ≤ (B - 1) * (B - k) := by
      have ha : 1 ≤ B - 1 := by omega
      have hb : 1 ≤ B - k := by omega
      exact Nat.mul_le_mul ha hb
    have h5 : B * k + (B - 1) * (B - k) = B * B + k - B := by
      have hSub : B * (B - k) = B * B - B * k := Nat.mul_sub B B k
      have h1Sub : 1 * (B - k) = B - k := Nat.one_mul (B - k)
      have hDist : (B - 1) * (B - k) = B * (B - k) - (B - k) := by
        have := Nat.sub_mul B 1 (B - k)
        rw [h1Sub] at this
        exact this
      have hBk : B * k ≤ B * B := Nat.mul_le_mul_left B (Nat.le_of_lt hlt)
      rw [hDist, hSub]
      omega
    omega
  · have hgt : B < k := by omega
    have hmin : min B k = B := Nat.min_eq_left (Nat.le_of_lt hgt)
    rw [hmin, Nat.mul_comm (2 * B - 1) B]
    have hstrict : 2 * B - 1 < k - 1 + B := by omega
    exact Nat.mul_lt_mul_of_pos_left hstrict (by omega)

end Algorithms.SkiRentalOnline

#print axioms Algorithms.SkiRentalOnline.ski_rental_upper_bound
#print axioms Algorithms.SkiRentalOnline.ski_rental_upper_bound_tight
#print axioms Algorithms.SkiRentalOnline.ski_rental_lower_bound
#print axioms Algorithms.SkiRentalOnline.ski_rental_general_lower_bound
#print axioms Algorithms.SkiRentalOnline.ski_rental_strict_suboptimal
