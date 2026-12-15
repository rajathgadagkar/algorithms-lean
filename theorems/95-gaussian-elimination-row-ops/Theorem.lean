/-
  Theorem 95: Gaussian Elimination — Row-Operation Invariance & Back-Substitution (Gauss 1809)
  Pure Lean 4 (v4.36.0), zero external dependencies.
-/

namespace Algorithms.GaussianElimination

/-! ### Part 1: Exact Rationals `Rat` via `(num : Int, den : Nat, 0 < den)` -/

/-- Raw fraction representation `(num, den)` with strictly positive denominator `den > 0`. -/
structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Cross-multiplication equivalence of raw fractions. -/
def RatRaw.equiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hab | hc0
  · omega
  · exact absurd hc0 hc

private theorem ratRaw_equiv_refl (a : RatRaw) : RatRaw.equiv a a := rfl

private theorem ratRaw_equiv_symm {a b : RatRaw} (h : RatRaw.equiv a b) : RatRaw.equiv b a :=
  h.symm

private theorem ratRaw_equiv_trans {a b c : RatRaw}
    (hab : RatRaw.equiv a b) (hbc : RatRaw.equiv b c) : RatRaw.equiv a c := by
  unfold RatRaw.equiv at hab hbc ⊢
  have hbne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  apply int_mul_right_cancel hbne
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

instance ratSetoid : Setoid RatRaw where
  r := RatRaw.equiv
  iseqv := ⟨ratRaw_equiv_refl, ratRaw_equiv_symm, ratRaw_equiv_trans⟩

/-- Exact rational numbers defined as the quotient of `RatRaw` by cross-multiplication. -/
def Rat : Type := Quotient ratSetoid

namespace Rat

def mk (n : Int) (d : Nat) (hd : 0 < d) : Rat :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def ofInt (z : Int) : Rat :=
  mk z 1 Nat.zero_lt_one

def zero : Rat := ofInt 0
def one : Rat := ofInt 1

instance : OfNat Rat 0 := ⟨zero⟩
instance : OfNat Rat 1 := ⟨one⟩

private def rawAdd (a b : RatRaw) : RatRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawNeg (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

private def rawMul (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawInv (a : RatRaw) : RatRaw :=
  if h1 : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

private theorem rawAdd_resp {a₁ a₂ b₁ b₂ : RatRaw}
    (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) : rawAdd a₁ b₁ ≈ rawAdd a₂ b₂ := by
  change (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b₁.den : Int) (a₂.den : Int) (b₂.den : Int),
                ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (a₁.den : Int) (b₂.den : Int) (b₁.den : Int), ← Int.mul_assoc]
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
            rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (a₁.den : Int) (b₂.den : Int) (a₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (b₁.den : Int) (a₂.den : Int) (a₁.den : Int),
                Int.mul_comm (b₁.den : Int) (a₁.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

private theorem rawNeg_resp {a₁ a₂ : RatRaw} (ha : a₁ ≈ a₂) : rawNeg a₁ ≈ rawNeg a₂ := by
  change (-a₁.num) * (a₂.den : Int) = (-a₂.num) * (a₁.den : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_resp {a₁ a₂ b₁ b₂ : RatRaw}
    (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) : rawMul a₁ b₁ ≈ rawMul a₂ b₂ := by
  change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm b₁.num (a₂.den : Int) (b₂.den : Int), ← Int.mul_assoc]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a₁.den : Int) b₂.num (b₁.den : Int), ← Int.mul_assoc]

private theorem rawInv_resp {a₁ a₂ : RatRaw} (ha : a₁ ≈ a₂) : rawInv a₁ ≈ rawInv a₂ := by
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  have hd1 : (0 : Int) < (a₁.den : Int) := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < (a₂.den : Int) := by have := a₂.den_pos; omega
  unfold rawInv
  split
  · rename_i h1
    have h2 : 0 < a₂.num := by
      have hp : 0 < a₂.num * (a₁.den : Int) := by
        rw [← ha]; exact Int.mul_pos h1 hd2
      by_cases hpos : 0 < a₂.num
      · exact hpos
      · have : a₂.num * (a₁.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    simp only [h2, ↓reduceDIte]
    change (a₁.den : Int) * (a₂.num.toNat : Int) = (a₂.den : Int) * (a₁.num.toNat : Int)
    have ht1 : (a₁.num.toNat : Int) = a₁.num := Int.toNat_of_nonneg (by omega)
    have ht2 : (a₂.num.toNat : Int) = a₂.num := Int.toNat_of_nonneg (by omega)
    rw [ht1, ht2, Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int), ha]
  · rename_i h1
    split
    · rename_i h1'
      have h2_not_pos : ¬(0 < a₂.num) := by
        intro hpos
        have hp : 0 < a₁.num * (a₂.den : Int) := by
          rw [ha]; exact Int.mul_pos hpos hd1
        have hn : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        omega
      have h2' : a₂.num < 0 := by
        have hn : a₂.num * (a₁.den : Int) < 0 := by
          rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1' hd2
        by_cases hneg : a₂.num < 0
        · exact hneg
        · have : 0 ≤ a₂.num * (a₁.den : Int) :=
            Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [h2_not_pos, h2', ↓reduceDIte]
      change (-(a₁.den : Int)) * ((-a₂.num).toNat : Int) =
             (-(a₂.den : Int)) * ((-a₁.num).toNat : Int)
      have ht1 : ((-a₁.num).toNat : Int) = -a₁.num := Int.toNat_of_nonneg (by omega)
      have ht2 : ((-a₂.num).toNat : Int) = -a₂.num := Int.toNat_of_nonneg (by omega)
      rw [ht1, ht2, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int), ha]
    · rename_i h1'
      have h10 : a₁.num = 0 := by omega
      have h20 : a₂.num = 0 := by
        rw [h10, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      have h2a : ¬(0 < a₂.num) := by omega
      have h2b : ¬(a₂.num < 0) := by omega
      simp only [h2a, h2b, ↓reduceDIte]
      exact ratRaw_equiv_refl _

def add : Rat → Rat → Rat :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))

def neg : Rat → Rat :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_resp ha))

def sub (a b : Rat) : Rat := add a (neg b)

def mul : Rat → Rat → Rat :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))

def inv : Rat → Rat :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a))
    (fun _ _ ha => Quotient.sound (rawInv_resp ha))

instance : Add Rat := ⟨add⟩
instance : Neg Rat := ⟨neg⟩
instance : Sub Rat := ⟨sub⟩
instance : Mul Rat := ⟨mul⟩

/-! ### Field Axioms for `Rat` -/

theorem add_comm (a b : Rat) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
         (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
  rw [Int.add_comm (x.num * (y.den : Int)), Nat.mul_comm y.den x.den]

theorem add_assoc (a b c : Rat) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
          z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) +
          (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)) *
          ((x.den * y.den * z.den : Nat) : Int)
  rw [Nat.mul_assoc x.den y.den z.den]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  have h1 : z.num * ((x.den : Int) * (y.den : Int)) = z.num * ((y.den : Int) * (x.den : Int)) := by
    rw [Int.mul_comm (x.den : Int) (y.den : Int)]
  rw [h1, Int.mul_comm (x.den : Int) (z.den : Int), Int.add_assoc]

theorem zero_add (a : Rat) : 0 + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) =
         x.num * ((1 * x.den : Nat) : Int)
  simp

theorem add_zero (a : Rat) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg (a : Rat) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (x.num * (x.den : Int) + (-x.num) * (x.den : Int)) * (1 : Int) =
         0 * ((x.den * x.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem neg_add (a : Rat) : (-a) + a = 0 := by
  rw [add_comm, add_neg]

theorem sub_eq_add_neg (a b : Rat) : a - b = a + (-b) := rfl

theorem sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]

theorem add_sub_cancel (a b : Rat) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]

theorem mul_comm (a b : Rat) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.num) * ((x.den * y.den : Nat) : Int)
  rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]

theorem mul_assoc (a b c : Rat) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * ((x.den * y.den * z.den : Nat) : Int)
  rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc]

theorem one_mul (a : Rat) : 1 * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
  simp

theorem mul_one (a : Rat) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Rat) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (0 * x.num) * (1 : Int) = 0 * ((1 * x.den : Nat) : Int)
  simp

theorem mul_zero (a : Rat) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (a b c : Rat) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change (x.num * (y.num * (z.den : Int) + z.num * (y.den : Int))) *
         (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) +
          (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
         ((x.den * (y.den * z.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
            x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * y.num) * ((z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num y.num (z.den : Int), Int.mul_assoc]
      _ = (x.num * y.num) * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            calc (z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
                = ((x.den : Int) * (z.den : Int)) * ((z.den : Int) * ((x.den : Int) * (y.den : Int))) := by
                    rw [Int.mul_comm ((x.den : Int) * (y.den : Int)), Int.mul_left_comm]
              _ = ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
                    congr 1
                    rw [Int.mul_left_comm (z.den : Int) (x.den : Int) (y.den : Int),
                        Int.mul_comm (z.den : Int) (y.den : Int)]
      _ = x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
            x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * z.num) * ((y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num z.num (y.den : Int), Int.mul_assoc]
      _ = (x.num * z.num) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            calc (y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
                = ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * ((x.den : Int) * (z.den : Int))) := by
                    rw [Int.mul_left_comm]
              _ = ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
                    congr 1
                    rw [Int.mul_left_comm]
      _ = x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  rw [h1, h2]

theorem add_mul (a b c : Rat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Rat} (ha : a ≠ 0) : a * a.inv = 1 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  have hne : x.num ≠ 0 := by
    intro h0
    apply ha
    apply Quotient.sound
    change x.num * (1 : Int) = 0 * (x.den : Int)
    rw [h0]; simp
  unfold rawMul rawInv
  split
  · rename_i hpos
    change (x.num * (x.den : Int)) * (1 : Int) = 1 * ((x.den * x.num.toNat : Nat) : Int)
    have ht : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (by omega)
    simp only [Int.natCast_mul, ht, Int.mul_one, Int.mul_comm]
  · rename_i hnpos
    have hneg : x.num < 0 := by omega
    simp only [hneg, ↓reduceDIte]
    change (x.num * (-(x.den : Int))) * (1 : Int) = 1 * ((x.den * (-x.num).toNat : Nat) : Int)
    have ht : ((-x.num).toNat : Int) = -x.num := Int.toNat_of_nonneg (by omega)
    simp only [Int.natCast_mul, ht, Int.mul_one, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {a : Rat} (ha : a ≠ 0) : a.inv * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_left_cancel {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  calc a = 1 * a := (one_mul a).symm
    _ = (c.inv * c) * a := by rw [inv_mul_cancel hc]
    _ = c.inv * (c * a) := mul_assoc _ _ _
    _ = c.inv * (c * b) := by rw [h]
    _ = (c.inv * c) * b := (mul_assoc _ _ _).symm
    _ = 1 * b := by rw [inv_mul_cancel hc]
    _ = b := one_mul b

theorem add_right_cancel {a b c : Rat} (h : a + c = b + c) : a = b := by
  calc a = (a + c) - c := (add_sub_cancel a c).symm
    _ = (b + c) - c := by rw [h]
    _ = b := add_sub_cancel b c

end Rat

/-! ### Part 2: Finite Sums, Linear Systems `A x = b`, and Elementary Row Operations -/

/-- Exact rational vector of dimension `n`. -/
abbrev Vec (n : Nat) := Fin n → Rat

/-- Exact rational `m × n` matrix. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → Rat

/-- Sum of `f j` over all indices `j : Fin n` with `k ≤ j.val`. -/
def sumFrom (n : Nat) (f : Fin n → Rat) (k : Nat) : Rat :=
  if h : k < n then
    f ⟨k, h⟩ + sumFrom n f (k + 1)
  else
    0
termination_by n - k

/-- Dot product of two rational vectors of dimension `n`. -/
def dot {n : Nat} (u v : Vec n) : Rat :=
  sumFrom n (fun j => u j * v j) 0

/-- `Solves A b x` asserts that `x` is an exact solution to `A x = b`. -/
def Solves {m n : Nat} (A : Mat m n) (b : Vec m) (x : Vec n) : Prop :=
  ∀ i : Fin m, dot (A i) x = b i

theorem sumFrom_congr {n : Nat} {f g : Fin n → Rat} (k : Nat)
    (hfg : ∀ j : Fin n, k ≤ j.val → f j = g j) :
    sumFrom n f k = sumFrom n g k := by
  unfold sumFrom
  split
  · rename_i hk
    have hhead : f ⟨k, hk⟩ = g ⟨k, hk⟩ := hfg ⟨k, hk⟩ (Nat.le_refl k)
    have htail : sumFrom n f (k + 1) = sumFrom n g (k + 1) :=
      sumFrom_congr (k + 1) (fun j hj => hfg j (by omega))
    rw [hhead, htail]
  · rfl
termination_by n - k

theorem sumFrom_add {n : Nat} (f g : Fin n → Rat) (k : Nat) :
    sumFrom n (fun j => f j + g j) k = sumFrom n f k + sumFrom n g k := by
  unfold sumFrom
  split
  · rename_i hk
    have ih := sumFrom_add f g (k + 1)
    rw [ih]
    calc (f ⟨k, hk⟩ + g ⟨k, hk⟩) + (sumFrom n f (k + 1) + sumFrom n g (k + 1))
        = f ⟨k, hk⟩ + (g ⟨k, hk⟩ + (sumFrom n f (k + 1) + sumFrom n g (k + 1))) :=
            Rat.add_assoc _ _ _
      _ = f ⟨k, hk⟩ + (sumFrom n f (k + 1) + (g ⟨k, hk⟩ + sumFrom n g (k + 1))) := by
            rw [← Rat.add_assoc (g ⟨k, hk⟩), Rat.add_comm (g ⟨k, hk⟩) (sumFrom n f (k + 1)),
                Rat.add_assoc]
      _ = (f ⟨k, hk⟩ + sumFrom n f (k + 1)) + (g ⟨k, hk⟩ + sumFrom n g (k + 1)) :=
            (Rat.add_assoc _ _ _).symm
  · exact (Rat.add_zero 0).symm
termination_by n - k

theorem sumFrom_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) (k : Nat) :
    sumFrom n (fun j => c * f j) k = c * sumFrom n f k := by
  unfold sumFrom
  split
  · rename_i hk
    have ih := sumFrom_mul_left c f (k + 1)
    rw [ih, Rat.mul_add]
  · exact (Rat.mul_zero c).symm
termination_by n - k

theorem sumFrom_of_lt {n : Nat} (f : Fin n → Rat) {k : Nat} (hk : k < n) :
    sumFrom n f k = f ⟨k, hk⟩ + sumFrom n f (k + 1) := by
  rw [sumFrom]
  simp only [hk, ↓reduceDIte]

theorem sumFrom_of_ge {n : Nat} (f : Fin n → Rat) {k : Nat} (hk : ¬(k < n)) :
    sumFrom n f k = 0 := by
  rw [sumFrom]
  simp only [hk, ↓reduceDIte]

theorem sumFrom_eq_of_zero_prefix {n : Nat} {f : Fin n → Rat} :
    ∀ k : Nat, (∀ j : Fin n, j.val < k → f j = 0) → sumFrom n f 0 = sumFrom n f k
  | 0, _ => rfl
  | k + 1, hzero => by
    have ih := sumFrom_eq_of_zero_prefix k (fun j hj => hzero j (by omega))
    rw [ih]
    by_cases hk : k < n
    · rw [sumFrom_of_lt f hk, hzero ⟨k, hk⟩ (Nat.lt_succ_self k), Rat.zero_add]
    · have hge : ¬(k + 1 < n) := by omega
      rw [sumFrom_of_ge f hk, sumFrom_of_ge f hge]

/-! ### Elementary Row Operations & Solution-Set Invariance -/

/-- Elementary Row Operation 1: swap rows `r₁` and `r₂`. -/
def swapMat {m n : Nat} (A : Mat m n) (r₁ r₂ : Fin m) : Mat m n :=
  fun i => if i = r₁ then A r₂ else if i = r₂ then A r₁ else A i

def swapVec {m : Nat} (b : Vec m) (r₁ r₂ : Fin m) : Vec m :=
  fun i => if i = r₁ then b r₂ else if i = r₂ then b r₁ else b i

/-- Elementary Row Operation 2: scale row `r` by a scalar `c`. -/
def scaleMat {m n : Nat} (A : Mat m n) (r : Fin m) (c : Rat) : Mat m n :=
  fun i j => if i = r then c * A r j else A i j

def scaleVec {m : Nat} (b : Vec m) (r : Fin m) (c : Rat) : Vec m :=
  fun i => if i = r then c * b r else b i

/-- Elementary Row Operation 3: replace row `dst` by `row(dst) + c * row(src)`. -/
def addScaledMat {m n : Nat} (A : Mat m n) (dst src : Fin m) (c : Rat) : Mat m n :=
  fun i j => if i = dst then A dst j + c * A src j else A i j

def addScaledVec {m : Nat} (b : Vec m) (dst src : Fin m) (c : Rat) : Vec m :=
  fun i => if i = dst then b dst + c * b src else b i

/-- Main Theorem 1a: Swapping two rows preserves the exact solution set. -/
theorem swapRows_preserves_solves {m n : Nat} (A : Mat m n) (b : Vec m)
    (r₁ r₂ : Fin m) (x : Vec n) :
    Solves (swapMat A r₁ r₂) (swapVec b r₁ r₂) x ↔ Solves A b x := by
  constructor
  · intro h i
    by_cases h1 : i = r₁
    · subst h1
      have hr2 := h r₂
      unfold swapMat swapVec at hr2
      by_cases h2 : r₂ = i
      · subst h2; simpa using hr2
      · simpa [h2] using hr2
    · by_cases h2 : i = r₂
      · subst h2
        have hr1 := h r₁
        unfold swapMat swapVec at hr1
        simpa using hr1
      · have hi := h i
        unfold swapMat swapVec at hi
        simpa [h1, h2] using hi
  · intro h i
    unfold swapMat swapVec
    split
    · exact h r₂
    · split
      · exact h r₁
      · exact h i

/-- Main Theorem 1b: Scaling a row by a nonzero scalar preserves the exact solution set. -/
theorem scaleRow_preserves_solves {m n : Nat} (A : Mat m n) (b : Vec m)
    (r : Fin m) {c : Rat} (hc : c ≠ 0) (x : Vec n) :
    Solves (scaleMat A r c) (scaleVec b r c) x ↔ Solves A b x := by
  have hdot : dot (scaleMat A r c r) x = c * dot (A r) x := by
    unfold dot scaleMat
    simp only [↓reduceIte]
    have hcongr : sumFrom n (fun j => c * A r j * x j) 0 =
                  sumFrom n (fun j => c * (A r j * x j)) 0 :=
      sumFrom_congr 0 (fun j _ => Rat.mul_assoc c (A r j) (x j))
    rw [hcongr, sumFrom_mul_left]
  constructor
  · intro h i
    by_cases hir : i = r
    · subst hir
      have hr := h i
      rw [hdot] at hr
      unfold scaleVec at hr
      simp only [↓reduceIte] at hr
      exact Rat.mul_left_cancel hc hr
    · have hi := h i
      unfold scaleMat scaleVec at hi
      simpa [hir] using hi
  · intro h i
    by_cases hir : i = r
    · subst hir
      rw [hdot]
      unfold scaleVec
      simp only [↓reduceIte]
      rw [h i]
    · unfold scaleMat scaleVec
      simpa [hir] using h i

/-- Main Theorem 1c: Adding a scalar multiple of one row to a distinct row preserves
    the exact solution set. -/
theorem addScaledRow_preserves_solves {m n : Nat} (A : Mat m n) (b : Vec m)
    {dst src : Fin m} (hne : dst ≠ src) (c : Rat) (x : Vec n) :
    Solves (addScaledMat A dst src c) (addScaledVec b dst src c) x ↔ Solves A b x := by
  have hdot : dot (addScaledMat A dst src c dst) x = dot (A dst) x + c * dot (A src) x := by
    unfold dot addScaledMat
    simp only [↓reduceIte]
    have h1 : sumFrom n (fun j => (A dst j + c * A src j) * x j) 0 =
              sumFrom n (fun j => A dst j * x j + c * (A src j * x j)) 0 :=
      sumFrom_congr 0 (fun j _ => by rw [Rat.add_mul, Rat.mul_assoc])
    rw [h1, sumFrom_add, sumFrom_mul_left]
  constructor
  · intro h i
    have hsrc : dot (A src) x = b src := by
      have hs := h src
      unfold addScaledMat addScaledVec at hs
      have hne' : src ≠ dst := hne.symm
      simpa [hne'] using hs
    by_cases hid : i = dst
    · subst hid
      have hd := h i
      rw [hdot, hsrc] at hd
      unfold addScaledVec at hd
      simp only [↓reduceIte] at hd
      exact Rat.add_right_cancel hd
    · have hi := h i
      unfold addScaledMat addScaledVec at hi
      simpa [hid] using hi
  · intro h i
    by_cases hid : i = dst
    · subst hid
      rw [hdot, h i, h src]
      unfold addScaledVec
      simp only [↓reduceIte]
    · unfold addScaledMat addScaledVec
      simpa [hid] using h i

/-- Packaged elementary row operations with validity side-conditions. -/
inductive RowOp (m : Nat) where
  | swap (r₁ r₂ : Fin m)
  | scale (r : Fin m) (c : Rat) (hc : c ≠ 0)
  | addScaled (dst src : Fin m) (hne : dst ≠ src) (c : Rat)

/-- Apply a single elementary row operation to an augmented linear system `(A, b)`. -/
def applyRowOp {m n : Nat} (op : RowOp m) (sys : Mat m n × Vec m) : Mat m n × Vec m :=
  match op with
  | .swap r₁ r₂ => (swapMat sys.1 r₁ r₂, swapVec sys.2 r₁ r₂)
  | .scale r c _ => (scaleMat sys.1 r c, scaleVec sys.2 r c)
  | .addScaled dst src _ c => (addScaledMat sys.1 dst src c, addScaledVec sys.2 dst src c)

/-- Apply a finite sequence of elementary row operations to `(A, b)`. -/
def applyRowOps {m n : Nat} : List (RowOp m) → Mat m n × Vec m → Mat m n × Vec m
  | [], sys => sys
  | op :: ops, sys => applyRowOps ops (applyRowOp op sys)

/-- Main Theorem 1d: Any finite sequence of valid elementary row operations preserves
    the exact solution set `{ x | Solves A b x }`. -/
theorem applyRowOps_preserves_solves {m n : Nat} (ops : List (RowOp m))
    (A : Mat m n) (b : Vec m) (x : Vec n) :
    let res := applyRowOps ops (A, b)
    Solves res.1 res.2 x ↔ Solves A b x := by
  induction ops generalizing A b with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    dsimp only [applyRowOps]
    have hstep : Solves (applyRowOp op (A, b)).1 (applyRowOp op (A, b)).2 x ↔ Solves A b x := by
      cases op with
      | swap r₁ r₂ => exact swapRows_preserves_solves A b r₁ r₂ x
      | scale r c hc => exact scaleRow_preserves_solves A b r hc x
      | addScaled dst src hne c => exact addScaledRow_preserves_solves A b hne c x
    exact (ih (applyRowOp op (A, b)).1 (applyRowOp op (A, b)).2).trans hstep

/-! ### Part 3: Upper-Triangular Back-Substitution & Uniqueness -/

/-- An `n × n` matrix `A` is upper-triangular if every entry strictly below the diagonal is `0`. -/
def IsUpperTriangular {n : Nat} (A : Mat n n) : Prop :=
  ∀ i j : Fin n, j.val < i.val → A i j = 0

/-- An `n × n` matrix `A` has nonzero diagonal entries. -/
def NonzeroDiag {n : Nat} (A : Mat n n) : Prop :=
  ∀ i : Fin n, A i i ≠ 0

/-- Functional update of entry `i` of a vector `x` to `v`. -/
def vecUpdate {n : Nat} (x : Vec n) (i : Fin n) (v : Rat) : Vec n :=
  fun j => if j = i then v else x j

/-- Bottom-up back-substitution loop computing entries `k-1, k-2, ..., 0`. -/
def backSubstDown {n : Nat} (A : Mat n n) (b : Vec n) : Nat → Vec n → Vec n
  | 0, x => x
  | k + 1, x =>
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      let s := sumFrom n (fun j => A i j * x j) (k + 1)
      let xi := (b i - s) * (A i i).inv
      backSubstDown A b k (vecUpdate x i xi)
    else
      backSubstDown A b k x

/-- Back-substitution solver for an `n × n` upper-triangular linear system `A x = b`. -/
def backSubst {n : Nat} (A : Mat n n) (b : Vec n) : Vec n :=
  backSubstDown A b n (fun _ => 0)

private theorem upper_tri_dot {n : Nat} {A : Mat n n} (hU : IsUpperTriangular A)
    (x : Vec n) (i : Fin n) :
    dot (A i) x = A i i * x i + sumFrom n (fun j => A i j * x j) (i.val + 1) := by
  unfold dot
  rw [sumFrom_eq_of_zero_prefix i.val (fun j hj => by rw [hU i j hj, Rat.zero_mul])]
  rw [sumFrom_of_lt (fun j => A i j * x j) i.isLt]

private theorem backSubstDown_spec {n : Nat} {A : Mat n n} {b : Vec n}
    (hU : IsUpperTriangular A) (hD : NonzeroDiag A) :
    ∀ (k : Nat) (x : Vec n),
      (∀ r : Fin n, k ≤ r.val → dot (A r) x = b r) →
      Solves A b (backSubstDown A b k x)
  | 0, x, hsat => fun r => hsat r (Nat.zero_le _)
  | k + 1, x, hsat => by
    unfold backSubstDown
    split
    · rename_i hk
      dsimp only
      let i : Fin n := ⟨k, hk⟩
      let s := sumFrom n (fun j => A i j * x j) (k + 1)
      let xi := (b i - s) * (A i i).inv
      let x' := vecUpdate x i xi
      apply backSubstDown_spec hU hD k x'
      intro r hr
      by_cases hkr : k = r.val
      · have hri : r = i := Fin.ext hkr.symm
        rw [hri, upper_tri_dot hU x' i]
        have hx'i : x' i = xi := by simp [x', vecUpdate]
        have hsum : sumFrom n (fun j => A i j * x' j) (i.val + 1) = s := by
          apply sumFrom_congr (i.val + 1)
          intro j hj
          have hne : j ≠ i := fun h => by subst h; omega
          simp [x', vecUpdate, hne]
        rw [hx'i, hsum]
        calc A i i * ((b i - s) * (A i i).inv) + s
            = (A i i * (A i i).inv) * (b i - s) + s := by
                rw [Rat.mul_comm (b i - s) (A i i).inv, ← Rat.mul_assoc]
          _ = 1 * (b i - s) + s := by rw [Rat.mul_inv_cancel (hD i)]
          _ = (b i - s) + s := by rw [Rat.one_mul]
          _ = b i := Rat.sub_add_cancel (b i) s
      · have hr' : k + 1 ≤ r.val := by omega
        have hdot_eq : dot (A r) x' = dot (A r) x := by
          rw [upper_tri_dot hU x' r, upper_tri_dot hU x r]
          have hne_r : r ≠ i := fun h => hkr (congrArg Fin.val h).symm
          have hx'r : x' r = x r := by simp [x', vecUpdate, hne_r]
          have hsum : sumFrom n (fun j => A r j * x' j) (r.val + 1) =
                      sumFrom n (fun j => A r j * x j) (r.val + 1) := by
            apply sumFrom_congr (r.val + 1)
            intro j hj
            have hne : j ≠ i := fun h => by
              have : j.val = k := congrArg Fin.val h
              omega
            simp [x', vecUpdate, hne]
          rw [hx'r, hsum]
        rw [hdot_eq]
        exact hsat r hr'
    · rename_i hk
      apply backSubstDown_spec hU hD k x
      intro r hr
      exact hsat r (by omega)

/-- Main Theorem 2a (Back-Substitution Correctness):
    For any upper-triangular system `A x = b` with nonzero diagonal entries,
    `backSubst A b` is an exact solution. -/
theorem backSubst_solves {n : Nat} {A : Mat n n} {b : Vec n}
    (hU : IsUpperTriangular A) (hD : NonzeroDiag A) :
    Solves A b (backSubst A b) :=
  backSubstDown_spec hU hD n (fun _ => 0) (fun r hr => by have := r.isLt; omega)

private theorem upper_tri_unique_aux {n : Nat} {A : Mat n n} {b : Vec n} {x y : Vec n}
    (hU : IsUpperTriangular A) (hD : NonzeroDiag A)
    (hx : Solves A b x) (hy : Solves A b y) :
    ∀ m : Nat, ∀ i : Fin n, n - m ≤ i.val → x i = y i
  | 0, i, hi => by have := i.isLt; omega
  | m + 1, i, hi => by
    by_cases hgt : n - m ≤ i.val
    · exact upper_tri_unique_aux hU hD hx hy m i hgt
    · have hsum : sumFrom n (fun j => A i j * x j) (i.val + 1) =
                  sumFrom n (fun j => A i j * y j) (i.val + 1) := by
        apply sumFrom_congr (i.val + 1)
        intro j hj
        have hjm : n - m ≤ j.val := by omega
        rw [upper_tri_unique_aux hU hD hx hy m j hjm]
      have hxi := hx i
      have hyi := hy i
      rw [upper_tri_dot hU x i] at hxi
      rw [upper_tri_dot hU y i] at hyi
      have heq : A i i * x i + sumFrom n (fun j => A i j * x j) (i.val + 1) =
                 A i i * y i + sumFrom n (fun j => A i j * x j) (i.val + 1) := by
        rw [hxi, ← hyi, hsum]
      exact Rat.mul_left_cancel (hD i) (Rat.add_right_cancel heq)

/-- Main Theorem 2b (Uniqueness of Solution for Upper-Triangular Systems):
    Any exact solution `x` to an upper-triangular system `A x = b` with nonzero
    diagonal entries equals `backSubst A b`. -/
theorem backSubst_unique {n : Nat} {A : Mat n n} {b : Vec n}
    (hU : IsUpperTriangular A) (hD : NonzeroDiag A)
    {x : Vec n} (hx : Solves A b x) :
    x = backSubst A b := by
  funext i
  exact upper_tri_unique_aux hU hD hx (backSubst_solves hU hD) n i (by omega)

/-- Main Theorem 3 (End-to-End Gaussian Elimination Correctness):
    If a finite sequence of valid elementary row operations reduces `(A, b)` to an
    upper-triangular system `(U, c)` with nonzero diagonal entries, then `backSubst U c`
    is the unique exact solution to the original system `A x = b`. -/
theorem gaussian_elimination_correct {n : Nat} (A : Mat n n) (b : Vec n)
    (ops : List (RowOp n))
    (hU : IsUpperTriangular (applyRowOps ops (A, b)).1)
    (hD : NonzeroDiag (applyRowOps ops (A, b)).1) :
    let res := applyRowOps ops (A, b)
    Solves A b (backSubst res.1 res.2) ∧
      ∀ x : Vec n, Solves A b x → x = backSubst res.1 res.2 := by
  dsimp only
  have hiff := fun x => applyRowOps_preserves_solves ops A b x
  constructor
  · exact (hiff (backSubst _ _)).mp (backSubst_solves hU hD)
  · intro x hx
    exact backSubst_unique hU hD ((hiff x).mpr hx)

#print axioms swapRows_preserves_solves
#print axioms scaleRow_preserves_solves
#print axioms addScaledRow_preserves_solves
#print axioms applyRowOps_preserves_solves
#print axioms backSubst_solves
#print axioms backSubst_unique
#print axioms gaussian_elimination_correct

end Algorithms.GaussianElimination
