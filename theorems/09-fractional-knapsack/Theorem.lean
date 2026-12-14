/-
  Fractional Knapsack: Greedy Ratio-Order Optimality (Dantzig 1957)
  Pure Lean 4 formalization with zero external dependencies.
  Uses exact non-negative rationals (zero floating-point approximations).
-/

namespace Algorithms.FractionalKnapsack

/-! ### Part 1: Exact Non-Negative Rationals (`NNRat`) -/

/-- Exact non-negative rational number `num / den` with `den > 0`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

def zero : NNRat := ⟨0, 1, Nat.zero_lt_one⟩
def one : NNRat := ⟨1, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : NNRat := ⟨n, 1, Nat.zero_lt_one⟩
def frac (a b : Nat) (hb : 0 < b) : NNRat := ⟨a, b, hb⟩

def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Cross-multiplied order `a ≤ b` iff `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : NNRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational equivalence `a ≈ b` iff `a.num * b.den = b.num * a.den`. -/
def equiv (a b : NNRat) : Prop :=
  a.num * b.den = b.num * a.den

instance : Add NNRat := ⟨NNRat.add⟩
instance : Mul NNRat := ⟨NNRat.mul⟩
instance : LE NNRat := ⟨NNRat.le⟩

theorem le_refl (a : NNRat) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : NNRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * c.den ≤ c.num * a.den
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
  have h3 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h4 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have ha : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have hc : c.num * a.den * b.den = c.num * b.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    rw [ha, hc]
    exact Nat.le_trans h1 (h3 ▸ h2)
  exact Nat.le_of_mul_le_mul_right h4 b.den_pos

theorem le_of_equiv {a b : NNRat} (h : equiv a b) : a ≤ b := Nat.le_of_eq h

theorem equiv_symm {a b : NNRat} (h : equiv a b) : equiv b a := h.symm

theorem add_le_add {a b c d : NNRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have lhs_eq : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den d.den, ← Nat.mul_assoc]
    have rhs_eq : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      ac_rfl
    rw [lhs_eq, rhs_eq]
    exact Nat.mul_le_mul_right _ hab
  have h2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have lhs_eq : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      ac_rfl
    have rhs_eq : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      ac_rfl
    rw [lhs_eq, rhs_eq]
    exact Nat.mul_le_mul_right _ hcd
  exact Nat.add_le_add h1 h2

theorem mul_le_mul_right {a b : NNRat} (c : NNRat) (hab : a ≤ b) : a * c ≤ b * c := by
  show (a.num * c.num) * (b.den * c.den) ≤ (b.num * c.num) * (a.den * c.den)
  have lhs_eq : (a.num * c.num) * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have rhs_eq : (b.num * c.num) * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [lhs_eq, rhs_eq]
  exact Nat.mul_le_mul_right _ hab

theorem mul_le_mul_left (c : NNRat) {a b : NNRat} (hab : a ≤ b) : c * a ≤ c * b := by
  show (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have lhs_eq : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have rhs_eq : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [lhs_eq, rhs_eq]
  exact Nat.mul_le_mul_right _ hab

theorem le_of_add_le_add_right {a b c : NNRat} (h : a + c ≤ b + c) : a ≤ b := by
  show a.num * b.den ≤ b.num * a.den
  change (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
         (b.num * c.den + c.num * b.den) * (a.den * c.den) at h
  rw [Nat.add_mul, Nat.add_mul] at h
  have hcancel : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by ac_rfl
  rw [hcancel] at h
  have h1 : a.num * c.den * (b.den * c.den) ≤ b.num * c.den * (a.den * c.den) :=
    Nat.le_of_add_le_add_right h
  have lhs_eq : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by ac_rfl
  have rhs_eq : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by ac_rfl
  rw [lhs_eq, rhs_eq] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos c.den_pos c.den_pos)

theorem le_of_mul_le_mul_ofNat_right {a b : NNRat} {k : Nat} (hk : 0 < k)
    (h : a * ofNat k ≤ b * ofNat k) : a ≤ b := by
  show a.num * b.den ≤ b.num * a.den
  change (a.num * k) * (b.den * 1) ≤ (b.num * k) * (a.den * 1) at h
  simp only [Nat.mul_one] at h
  have lhs_eq : a.num * k * b.den = (a.num * b.den) * k := by ac_rfl
  have rhs_eq : b.num * k * a.den = (b.num * a.den) * k := by ac_rfl
  rw [lhs_eq, rhs_eq] at h
  exact Nat.le_of_mul_le_mul_right h hk

theorem add_mul_right_distrib_equiv (a b c : NNRat) :
    equiv ((a + b) * c) (a * c + b * c) := by
  show (a.num * b.den + b.num * a.den) * c.num * (a.den * c.den * (b.den * c.den)) =
       (a.num * c.num * (b.den * c.den) + b.num * c.num * (a.den * c.den)) * (a.den * b.den * c.den)
  simp only [Nat.add_mul]
  congr 1 <;> ac_rfl

theorem add_four_rearrange_equiv (a b c d : NNRat) :
    equiv ((a + b) + (c + d)) ((a + c) + (b + d)) := by
  show ((a.num * b.den + b.num * a.den) * (c.den * d.den) +
        (c.num * d.den + d.num * c.den) * (a.den * b.den)) *
       (a.den * c.den * (b.den * d.den)) =
       ((a.num * c.den + c.num * a.den) * (b.den * d.den) +
        (b.num * d.den + d.num * b.den) * (a.den * c.den)) *
       (a.den * b.den * (c.den * d.den))
  simp only [Nat.add_mul]
  have h1 : a.num * b.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) =
            a.num * c.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
  have h2 : b.num * a.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) =
            b.num * d.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
  have h3 : c.num * d.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) =
            c.num * a.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
  have h4 : d.num * c.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) =
            d.num * b.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
  rw [h1, h2, h3, h4]
  omega

theorem mul_ofNat_assoc_equiv (x : NNRat) (a b : Nat) :
    equiv (x * ofNat a * ofNat b) (x * ofNat (a * b)) := by
  show x.num * a * b * (x.den * 1) = x.num * (a * b) * (x.den * 1 * 1)
  simp only [Nat.mul_one]
  ac_rfl

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : ofNat a ≤ ofNat b := by
  show a * 1 ≤ b * 1
  omega

theorem zero_add_equiv (a : NNRat) : equiv (zero + a) a := by
  show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  simp

theorem add_zero_equiv (a : NNRat) : equiv (a + zero) a := by
  show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  simp

theorem zero_mul_equiv (a : NNRat) : equiv (zero * a) zero := by
  show 0 * a.num * 1 = 0 * (1 * a.den)
  simp

theorem one_mul_equiv (a : NNRat) : equiv (one * a) a := by
  show 1 * a.num * a.den = a.num * (1 * a.den)
  simp

theorem frac_mul_den_equiv (a b : Nat) (hb : 0 < b) :
    equiv (frac a b hb * ofNat b) (ofNat a) := by
  show a * b * 1 = a * (b * 1)
  simp

theorem ofNat_add_equiv (a b : Nat) : equiv (ofNat a + ofNat b) (ofNat (a + b)) := by
  show (a * 1 + b * 1) * 1 = (a + b) * (1 * 1)
  simp

/-- Cross-multiplication exchange lemma (no subtraction):
    If `x ≤ 1` and `p * q ≤ r * s` in `Nat` (here `v_k * w_i ≤ v_i * w_k`), then
    `x * (v_i * w_k) + 1 * (v_k * w_i) ≤ 1 * (v_i * w_k) + x * (v_k * w_i)`. -/
theorem exchange_take_one (x : NNRat) (hx : x ≤ one) (A B : Nat) (hBA : B ≤ A) :
    x * ofNat A + one * ofNat B ≤ one * ofNat A + x * ofNat B := by
  show (x.num * A * (1 * 1) + 1 * B * (x.den * 1)) * (1 * 1 * (x.den * 1)) ≤
       (1 * A * (x.den * 1) + x.num * B * (1 * 1)) * (x.den * 1 * (1 * 1))
  simp only [Nat.mul_one, Nat.one_mul]
  have hx' : x.num ≤ x.den := by
    change x.num * 1 ≤ 1 * x.den at hx
    omega
  have hcore : x.num * A + B * x.den ≤ A * x.den + x.num * B := by
    have hsub1 : x.den = x.num + (x.den - x.num) := by omega
    have hsub2 : A = B + (A - B) := by omega
    rw [hsub1, hsub2]
    have h1 : x.num * (B + (A - B)) = x.num * B + x.num * (A - B) := Nat.mul_add _ _ _
    have h2 : B * (x.num + (x.den - x.num)) = B * x.num + B * (x.den - x.num) := Nat.mul_add _ _ _
    have h3 : (B + (A - B)) * (x.num + (x.den - x.num)) =
        B * x.num + B * (x.den - x.num) + (A - B) * x.num + (A - B) * (x.den - x.num) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have h4 : (A - B) * x.num = x.num * (A - B) := Nat.mul_comm _ _
    have h5 : B * x.num = x.num * B := Nat.mul_comm _ _
    omega
  exact Nat.mul_le_mul_right x.den hcore

end NNRat

/-! ### Part 2: Fractional Knapsack Problem & Greedy Algorithm -/

/-- A knapsack item with positive weight and non-negative value. -/
structure Item where
  weight : Nat
  value : Nat
  weight_pos : 0 < weight
deriving DecidableEq

/-- Exact ratio comparison `a.value / a.weight ≥ b.value / b.weight` via cross-multiplication. -/
def RatioGe (a b : Item) : Prop :=
  b.value * a.weight ≤ a.value * b.weight

/-- A list of items is sorted in non-increasing order of value-to-weight ratio. -/
inductive RatioSorted : List Item → Prop where
  | nil : RatioSorted []
  | single (a : Item) : RatioSorted [a]
  | cons {a b : Item} {xs : List Item} :
      RatioGe a b → RatioSorted (b :: xs) → RatioSorted (a :: b :: xs)

theorem ratioGe_trans {a b c : Item} (hab : RatioGe a b) (hbc : RatioGe b c) : RatioGe a c := by
  show c.value * a.weight ≤ a.value * c.weight
  have h1 : c.value * b.weight * a.weight ≤ b.value * c.weight * a.weight :=
    Nat.mul_le_mul_right a.weight hbc
  have h2 : b.value * a.weight * c.weight ≤ a.value * b.weight * c.weight :=
    Nat.mul_le_mul_right c.weight hab
  have h3 : b.value * c.weight * a.weight = b.value * a.weight * c.weight := by ac_rfl
  have h4 : c.value * a.weight * b.weight ≤ a.value * c.weight * b.weight := by
    have hl : c.value * a.weight * b.weight = c.value * b.weight * a.weight := by ac_rfl
    have hr : a.value * c.weight * b.weight = a.value * b.weight * c.weight := by ac_rfl
    rw [hl, hr]
    exact Nat.le_trans h1 (h3 ▸ h2)
  exact Nat.le_of_mul_le_mul_right h4 b.weight_pos

theorem ratioSorted_tail {a : Item} {xs : List Item} (h : RatioSorted (a :: xs)) :
    RatioSorted xs := by
  cases h with
  | single _ => exact RatioSorted.nil
  | cons _ hs => exact hs

theorem ratioSorted_head_ge {a : Item} {xs : List Item} (h : RatioSorted (a :: xs)) :
    ∀ x ∈ xs, RatioGe a x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy => exact ratioGe_trans hab (ih hby x hxy)

/-- Sum of weights of a list of items. -/
def sumWeights : List Item → Nat
  | [] => 0
  | it :: rest => it.weight + sumWeights rest

/-- Total weight of a fractional allocation `xs` on `items`: `∑ x_i * w_i`. -/
def totalWeight : List Item → List NNRat → NNRat
  | [], _ => NNRat.zero
  | _, [] => NNRat.zero
  | it :: rest, x :: xs => x * NNRat.ofNat it.weight + totalWeight rest xs

/-- Total value of a fractional allocation `xs` on `items`: `∑ x_i * v_i`. -/
def totalValue : List Item → List NNRat → NNRat
  | [], _ => NNRat.zero
  | _, [] => NNRat.zero
  | it :: rest, x :: xs => x * NNRat.ofNat it.value + totalValue rest xs

/-- Feasibility of a fractional allocation `xs` for `items` and capacity `W`:
    same length, every fraction in `[0, 1]`, and total weight `≤ W`. -/
def Feasible (W : Nat) (items : List Item) (xs : List NNRat) : Prop :=
  xs.length = items.length ∧
  (∀ x ∈ xs, x ≤ NNRat.one) ∧
  totalWeight items xs ≤ NNRat.ofNat W

/-- **Dantzig's Greedy Fractional Knapsack Algorithm (1957)** on a ratio-sorted item list:
    takes each item completely while it fits, then takes the exact fraction `rem / w_i`
    of the first item that exceeds remaining capacity, and `0` thereafter. -/
def greedyKnapsack (rem : Nat) : List Item → List NNRat
  | [] => []
  | it :: rest =>
    if it.weight ≤ rem then
      NNRat.one :: greedyKnapsack (rem - it.weight) rest
    else
      NNRat.frac rem it.weight it.weight_pos :: greedyKnapsack 0 rest

/-! ### Part 3: Feasibility of the Greedy Solution -/

theorem length_greedyKnapsack (rem : Nat) (items : List Item) :
    (greedyKnapsack rem items).length = items.length := by
  induction items generalizing rem with
  | nil => rfl
  | cons it rest ih =>
    simp only [greedyKnapsack]
    split <;> simp [ih]

theorem greedyKnapsack_le_one (rem : Nat) (items : List Item) :
    ∀ x ∈ greedyKnapsack rem items, x ≤ NNRat.one := by
  induction items generalizing rem with
  | nil => intro x hx; cases hx
  | cons it rest ih =>
    intro x hx
    simp only [greedyKnapsack] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      cases hx with
      | inl hx1 => rw [hx1]; exact NNRat.le_refl _
      | inr h => exact ih _ x h
    · rename_i hlt
      simp only [List.mem_cons] at hx
      cases hx with
      | inl hxeq =>
        rw [hxeq]
        show rem * 1 ≤ 1 * it.weight
        omega
      | inr h => exact ih 0 x h

theorem greedyKnapsack_zero_weight (items : List Item) :
    NNRat.equiv (totalWeight items (greedyKnapsack 0 items)) NNRat.zero := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have hnot : ¬ (it.weight ≤ 0) := by have := it.weight_pos; omega
    simp only [greedyKnapsack, hnot, ↓reduceIte, totalWeight]
    have h0 : NNRat.frac 0 it.weight it.weight_pos * NNRat.ofNat it.weight =
        ⟨0 * it.weight, it.weight * 1, Nat.mul_pos it.weight_pos Nat.zero_lt_one⟩ := rfl
    show ((0 * it.weight) * (totalWeight rest (greedyKnapsack 0 rest)).den +
          (totalWeight rest (greedyKnapsack 0 rest)).num * (it.weight * 1)) * 1 =
         0 * (it.weight * 1 * (totalWeight rest (greedyKnapsack 0 rest)).den)
    change (totalWeight rest (greedyKnapsack 0 rest)).num * 1 =
           0 * (totalWeight rest (greedyKnapsack 0 rest)).den at ih
    simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one] at ih ⊢
    rw [ih, Nat.zero_mul]

theorem greedyKnapsack_zero_value (items : List Item) :
    NNRat.equiv (totalValue items (greedyKnapsack 0 items)) NNRat.zero := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have hnot : ¬ (it.weight ≤ 0) := by have := it.weight_pos; omega
    simp only [greedyKnapsack, hnot, ↓reduceIte, totalValue]
    show ((0 * it.value) * (totalValue rest (greedyKnapsack 0 rest)).den +
          (totalValue rest (greedyKnapsack 0 rest)).num * (it.weight * 1)) * 1 =
         0 * (it.weight * 1 * (totalValue rest (greedyKnapsack 0 rest)).den)
    change (totalValue rest (greedyKnapsack 0 rest)).num * 1 =
           0 * (totalValue rest (greedyKnapsack 0 rest)).den at ih
    simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one] at ih ⊢
    rw [ih, Nat.zero_mul]

theorem greedyKnapsack_weight_le (rem : Nat) (items : List Item) :
    totalWeight items (greedyKnapsack rem items) ≤ NNRat.ofNat rem := by
  induction items generalizing rem with
  | nil => exact NNRat.ofNat_le_ofNat (Nat.zero_le _)
  | cons it rest ih =>
    simp only [greedyKnapsack]
    split
    · rename_i hle
      simp only [totalWeight]
      have h1 : NNRat.one * NNRat.ofNat it.weight ≤ NNRat.ofNat it.weight :=
        NNRat.le_of_equiv (NNRat.one_mul_equiv _)
      have h2 : totalWeight rest (greedyKnapsack (rem - it.weight) rest) ≤
          NNRat.ofNat (rem - it.weight) := ih (rem - it.weight)
      have h3 := NNRat.add_le_add h1 h2
      have h4 : NNRat.ofNat it.weight + NNRat.ofNat (rem - it.weight) ≤ NNRat.ofNat rem := by
        have heq := NNRat.ofNat_add_equiv it.weight (rem - it.weight)
        have hsum : it.weight + (rem - it.weight) = rem := by omega
        rw [hsum] at heq
        exact NNRat.le_of_equiv heq
      exact NNRat.le_trans h3 h4
    · rename_i hnle
      simp only [totalWeight]
      have h1 : NNRat.frac rem it.weight it.weight_pos * NNRat.ofNat it.weight ≤ NNRat.ofNat rem :=
        NNRat.le_of_equiv (NNRat.frac_mul_den_equiv rem it.weight it.weight_pos)
      have h2 : totalWeight rest (greedyKnapsack 0 rest) ≤ NNRat.zero :=
        NNRat.le_of_equiv (greedyKnapsack_zero_weight rest)
      have h3 := NNRat.add_le_add h1 h2
      exact NNRat.le_trans h3 (NNRat.le_of_equiv (NNRat.add_zero_equiv _))

/-- The greedy fractional knapsack allocation is always feasible. -/
theorem greedyKnapsack_feasible (W : Nat) (items : List Item) :
    Feasible W items (greedyKnapsack W items) :=
  ⟨length_greedyKnapsack W items, greedyKnapsack_le_one W items, greedyKnapsack_weight_le W items⟩

/-! ### Part 4: Optimality Proof via Exact LP Duality / Threshold Ratio Exchange -/

/-- Case 1: When total item weight fits inside `rem`, greedy takes 100% of every item,
    which trivially dominates every allocation with `x_i ≤ 1`. -/
theorem greedyKnapsack_optimal_of_fits (rem : Nat) (items : List Item)
    (hfit : sumWeights items ≤ rem) :
    ∀ xs : List NNRat, xs.length = items.length → (∀ x ∈ xs, x ≤ NNRat.one) →
      totalValue items xs ≤ totalValue items (greedyKnapsack rem items) := by
  induction items generalizing rem with
  | nil =>
    intro xs _ _
    cases xs <;> exact NNRat.le_refl _
  | cons it rest ih =>
    intro xs hlen hle1
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      simp only [sumWeights] at hfit
      have hit : it.weight ≤ rem := by omega
      simp only [greedyKnapsack, hit, ↓reduceIte, totalValue]
      have h1 : x * NNRat.ofNat it.value ≤ NNRat.one * NNRat.ofNat it.value :=
        NNRat.mul_le_mul_right _ (hle1 x (List.Mem.head xs'))
      have h2 : totalValue rest xs' ≤ totalValue rest (greedyKnapsack (rem - it.weight) rest) :=
        ih (rem - it.weight) (by omega) xs' (by simp at hlen; exact hlen)
           (fun y hy => hle1 y (List.Mem.tail x hy))
      exact NNRat.add_le_add h1 h2

/-- Helper for tail items after the threshold item: if every item in `rest` has ratio `≤ piv`,
    then `totalValue rest xs * piv.weight ≤ totalWeight rest xs * piv.value`. -/
theorem tail_value_le_weight_ratio (piv : Item) (rest : List Item)
    (hge : ∀ it ∈ rest, RatioGe piv it) :
    ∀ xs : List NNRat, xs.length = rest.length →
      totalValue rest xs * NNRat.ofNat piv.weight ≤
        totalWeight rest xs * NNRat.ofNat piv.value := by
  induction rest with
  | nil =>
    intro xs _
    cases xs <;> exact NNRat.le_of_equiv (NNRat.zero_mul_equiv _) |> fun h =>
      NNRat.le_trans h (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.zero_mul_equiv _)))
  | cons it rest' ih =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      simp only [totalValue, totalWeight]
      have hrat : it.value * piv.weight ≤ piv.value * it.weight :=
        hge it (List.Mem.head rest')
      have hhead : x * NNRat.ofNat it.value * NNRat.ofNat piv.weight ≤
          x * NNRat.ofNat it.weight * NNRat.ofNat piv.value := by
        have h1 := NNRat.le_of_equiv (NNRat.mul_ofNat_assoc_equiv x it.value piv.weight)
        have h2 := NNRat.mul_le_mul_left x (NNRat.ofNat_le_ofNat hrat)
        have h3 := NNRat.le_of_equiv
          (NNRat.equiv_symm (NNRat.mul_ofNat_assoc_equiv x it.weight piv.value))
        have hcomm : it.weight * piv.value = piv.value * it.weight := Nat.mul_comm _ _
        rw [hcomm] at h3
        exact NNRat.le_trans h1 (NNRat.le_trans h2 h3)
      have htail := ih (fun u hu => hge u (List.Mem.tail it hu)) xs' (by simp at hlen; exact hlen)
      have hsum := NNRat.add_le_add hhead htail
      have hl := NNRat.le_of_equiv
        (NNRat.add_mul_right_distrib_equiv (x * NNRat.ofNat it.value) (totalValue rest' xs') (NNRat.ofNat piv.weight))
      have hr := NNRat.le_of_equiv
        (NNRat.equiv_symm (NNRat.add_mul_right_distrib_equiv (x * NNRat.ofNat it.weight) (totalWeight rest' xs') (NNRat.ofNat piv.value)))
      exact NNRat.le_trans hl (NNRat.le_trans hsum hr)

/-- Case 2 (Threshold / LP Duality Lemma):
    When `rem < sumWeights items` and `RatioSorted items`, there exists a threshold item `piv`
    such that:
    1. the greedy solution saturates capacity (`totalWeight items g ≥ rem`), and
    2. for every allocation `xs` with `x_i ≤ 1`,
       `totalValue items xs * piv.weight + totalWeight items g * piv.value ≤
        totalValue items g * piv.weight + totalWeight items xs * piv.value`. -/
theorem greedyKnapsack_duality_lemma (items : List Item) (hsort : RatioSorted items) :
    ∀ (rem : Nat), rem < sumWeights items →
      ∃ piv : Item,
        piv ∈ items ∧
        (NNRat.ofNat rem ≤ totalWeight items (greedyKnapsack rem items)) ∧
        (∀ xs : List NNRat, xs.length = items.length → (∀ x ∈ xs, x ≤ NNRat.one) →
          totalValue items xs * NNRat.ofNat piv.weight +
            totalWeight items (greedyKnapsack rem items) * NNRat.ofNat piv.value ≤
          totalValue items (greedyKnapsack rem items) * NNRat.ofNat piv.weight +
            totalWeight items xs * NNRat.ofNat piv.value) := by
  induction items with
  | nil =>
    intro rem hlt
    simp [sumWeights] at hlt
  | cons it rest ih =>
    intro rem hlt
    by_cases hfit : it.weight ≤ rem
    · have hlt_rest : rem - it.weight < sumWeights rest := by
        simp only [sumWeights] at hlt
        omega
      obtain ⟨piv, hpiv_mem, hcap_rest, hdual_rest⟩ :=
        ih (ratioSorted_tail hsort) (rem - it.weight) hlt_rest
      have hrat : RatioGe it piv := ratioSorted_head_ge hsort piv hpiv_mem
      refine ⟨piv, List.Mem.tail it hpiv_mem, ?_, ?_⟩
      · simp only [greedyKnapsack, hfit, ↓reduceIte, totalWeight]
        have hsum : it.weight + (rem - it.weight) = rem := by omega
        have h0 : NNRat.ofNat rem ≤ NNRat.ofNat it.weight + NNRat.ofNat (rem - it.weight) := by
          have heq := NNRat.equiv_symm (NNRat.ofNat_add_equiv it.weight (rem - it.weight))
          rw [hsum] at heq
          exact NNRat.le_of_equiv heq
        have h1 : NNRat.ofNat it.weight ≤ NNRat.one * NNRat.ofNat it.weight :=
          NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.one_mul_equiv _))
        exact NNRat.le_trans h0 (NNRat.add_le_add h1 hcap_rest)
      · intro xs hlen hle1
        cases xs with
        | nil => simp at hlen
        | cons x xs' =>
          simp only [greedyKnapsack, hfit, ↓reduceIte, totalValue, totalWeight]
          let g_rest := greedyKnapsack (rem - it.weight) rest
          have hhead_ex :
              x * NNRat.ofNat it.value * NNRat.ofNat piv.weight +
                NNRat.one * NNRat.ofNat it.weight * NNRat.ofNat piv.value ≤
              NNRat.one * NNRat.ofNat it.value * NNRat.ofNat piv.weight +
                x * NNRat.ofNat it.weight * NNRat.ofNat piv.value := by
            have hA : piv.value * it.weight ≤ it.value * piv.weight := hrat
            have hcore := NNRat.exchange_take_one x (hle1 x (List.Mem.head xs'))
              (it.value * piv.weight) (piv.value * it.weight) hA
            have hl1 := NNRat.le_of_equiv (NNRat.mul_ofNat_assoc_equiv x it.value piv.weight)
            have hl2 : NNRat.one * NNRat.ofNat it.weight * NNRat.ofNat piv.value ≤
                NNRat.one * NNRat.ofNat (piv.value * it.weight) := by
              have := NNRat.le_of_equiv (NNRat.mul_ofNat_assoc_equiv NNRat.one it.weight piv.value)
              rwa [Nat.mul_comm it.weight piv.value] at this
            have hr1 := NNRat.le_of_equiv
              (NNRat.equiv_symm (NNRat.mul_ofNat_assoc_equiv NNRat.one it.value piv.weight))
            have hr2 : NNRat.ofNat (piv.value * it.weight) = NNRat.ofNat (it.weight * piv.value) := by
              rw [Nat.mul_comm]
            have hr2' : x * NNRat.ofNat (piv.value * it.weight) ≤
                x * NNRat.ofNat it.weight * NNRat.ofNat piv.value := by
              rw [hr2]
              exact NNRat.le_of_equiv
                (NNRat.equiv_symm (NNRat.mul_ofNat_assoc_equiv x it.weight piv.value))
            exact NNRat.le_trans (NNRat.add_le_add hl1 hl2)
              (NNRat.le_trans hcore (NNRat.add_le_add hr1 hr2'))
          have htail_ex := hdual_rest xs' (by simp at hlen; exact hlen)
            (fun y hy => hle1 y (List.Mem.tail x hy))
          have hcomb := NNRat.add_le_add hhead_ex htail_ex
          have hl_dist := NNRat.add_le_add
            (NNRat.le_of_equiv (NNRat.add_mul_right_distrib_equiv
              (x * NNRat.ofNat it.value) (totalValue rest xs') (NNRat.ofNat piv.weight)))
            (NNRat.le_of_equiv (NNRat.add_mul_right_distrib_equiv
              (NNRat.one * NNRat.ofNat it.weight) (totalWeight rest g_rest) (NNRat.ofNat piv.value)))
          have hl_rearr := NNRat.le_of_equiv (NNRat.add_four_rearrange_equiv
            (x * NNRat.ofNat it.value * NNRat.ofNat piv.weight)
            (totalValue rest xs' * NNRat.ofNat piv.weight)
            (NNRat.one * NNRat.ofNat it.weight * NNRat.ofNat piv.value)
            (totalWeight rest g_rest * NNRat.ofNat piv.value))
          have hr_rearr := NNRat.le_of_equiv (NNRat.add_four_rearrange_equiv
            (NNRat.one * NNRat.ofNat it.value * NNRat.ofNat piv.weight)
            (x * NNRat.ofNat it.weight * NNRat.ofNat piv.value)
            (totalValue rest g_rest * NNRat.ofNat piv.weight)
            (totalWeight rest xs' * NNRat.ofNat piv.value))
          have hr_dist := NNRat.add_le_add
            (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.add_mul_right_distrib_equiv
              (NNRat.one * NNRat.ofNat it.value) (totalValue rest g_rest) (NNRat.ofNat piv.weight))))
            (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.add_mul_right_distrib_equiv
              (x * NNRat.ofNat it.weight) (totalWeight rest xs') (NNRat.ofNat piv.value))))
          exact NNRat.le_trans hl_dist
            (NNRat.le_trans hl_rearr (NNRat.le_trans hcomb (NNRat.le_trans hr_rearr hr_dist)))
    · -- `it` is the threshold (fractional) item!
      refine ⟨it, List.Mem.head rest, ?_, ?_⟩
      · simp only [greedyKnapsack, hfit, ↓reduceIte, totalWeight]
        have h1 : NNRat.ofNat rem ≤
            NNRat.frac rem it.weight it.weight_pos * NNRat.ofNat it.weight :=
          NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.frac_mul_den_equiv rem it.weight it.weight_pos))
        have h2 : NNRat.zero ≤ totalWeight rest (greedyKnapsack 0 rest) :=
          NNRat.le_of_equiv (NNRat.equiv_symm (greedyKnapsack_zero_weight rest))
        have h0 := NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.add_zero_equiv (NNRat.ofNat rem)))
        exact NNRat.le_trans h0 (NNRat.add_le_add h1 h2)
      · intro xs hlen _
        cases xs with
        | nil => simp at hlen
        | cons x xs' =>
          simp only [greedyKnapsack, hfit, ↓reduceIte, totalValue, totalWeight]
          let g0 := NNRat.frac rem it.weight it.weight_pos
          let g_rest := greedyKnapsack 0 rest
          -- For the head item `it`, `x * v * w + g0 * w * v ≤ g0 * v * w + x * w * v` is an exact equivalence!
          have hhead_ex :
              x * NNRat.ofNat it.value * NNRat.ofNat it.weight +
                g0 * NNRat.ofNat it.weight * NNRat.ofNat it.value ≤
              g0 * NNRat.ofNat it.value * NNRat.ofNat it.weight +
                x * NNRat.ofNat it.weight * NNRat.ofNat it.value := by
            have h1 : NNRat.equiv (x * NNRat.ofNat it.value * NNRat.ofNat it.weight)
                (x * NNRat.ofNat it.weight * NNRat.ofNat it.value) := by
              show x.num * it.value * it.weight * (x.den * 1 * 1) =
                   x.num * it.weight * it.value * (x.den * 1 * 1)
              ac_rfl
            have h2 : NNRat.equiv (g0 * NNRat.ofNat it.weight * NNRat.ofNat it.value)
                (g0 * NNRat.ofNat it.value * NNRat.ofNat it.weight) := by
              show g0.num * it.weight * it.value * (g0.den * 1 * 1) =
                   g0.num * it.value * it.weight * (g0.den * 1 * 1)
              ac_rfl
            have hswap : ∀ a b : NNRat, NNRat.equiv (a + b) (b + a) := by
              intro a b
              show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
                   (b.num * a.den + a.num * b.den) * (a.den * b.den)
              rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]
            exact NNRat.le_trans (NNRat.add_le_add (NNRat.le_of_equiv h1) (NNRat.le_of_equiv h2))
              (NNRat.le_of_equiv (hswap _ _))
          -- For the tail `rest`, `g_rest` has zero weight & zero value, and `tail_value_le_weight_ratio` applies!
          have htail_val := tail_value_le_weight_ratio it rest (ratioSorted_head_ge hsort) xs'
            (by simp at hlen; exact hlen)
          have hzw : totalWeight rest g_rest * NNRat.ofNat it.value ≤ NNRat.zero := by
            have h1 := NNRat.mul_le_mul_right (NNRat.ofNat it.value)
              (NNRat.le_of_equiv (greedyKnapsack_zero_weight rest))
            exact NNRat.le_trans h1 (NNRat.le_of_equiv (NNRat.zero_mul_equiv _))
          have hzv : NNRat.zero ≤ totalValue rest g_rest * NNRat.ofNat it.weight := by
            have h1 := NNRat.mul_le_mul_right (NNRat.ofNat it.weight)
              (NNRat.le_of_equiv (NNRat.equiv_symm (greedyKnapsack_zero_value rest)))
            exact NNRat.le_trans (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.zero_mul_equiv _))) h1
          have htail_ex :
              totalValue rest xs' * NNRat.ofNat it.weight +
                totalWeight rest g_rest * NNRat.ofNat it.value ≤
              totalValue rest g_rest * NNRat.ofNat it.weight +
                totalWeight rest xs' * NNRat.ofNat it.value := by
            have h1 := NNRat.add_le_add htail_val hzw
            have h2 := NNRat.le_of_equiv (NNRat.add_zero_equiv (totalWeight rest xs' * NNRat.ofNat it.value))
            have h3 := NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.zero_add_equiv (totalWeight rest xs' * NNRat.ofNat it.value)))
            have h4 := NNRat.add_le_add hzv (NNRat.le_refl (totalWeight rest xs' * NNRat.ofNat it.value))
            exact NNRat.le_trans h1 (NNRat.le_trans h2 (NNRat.le_trans h3 h4))
          have hcomb := NNRat.add_le_add hhead_ex htail_ex
          have hl_dist := NNRat.add_le_add
            (NNRat.le_of_equiv (NNRat.add_mul_right_distrib_equiv
              (x * NNRat.ofNat it.value) (totalValue rest xs') (NNRat.ofNat it.weight)))
            (NNRat.le_of_equiv (NNRat.add_mul_right_distrib_equiv
              (g0 * NNRat.ofNat it.weight) (totalWeight rest g_rest) (NNRat.ofNat it.value)))
          have hl_rearr := NNRat.le_of_equiv (NNRat.add_four_rearrange_equiv
            (x * NNRat.ofNat it.value * NNRat.ofNat it.weight)
            (totalValue rest xs' * NNRat.ofNat it.weight)
            (g0 * NNRat.ofNat it.weight * NNRat.ofNat it.value)
            (totalWeight rest g_rest * NNRat.ofNat it.value))
          have hr_rearr := NNRat.le_of_equiv (NNRat.add_four_rearrange_equiv
            (g0 * NNRat.ofNat it.value * NNRat.ofNat it.weight)
            (x * NNRat.ofNat it.weight * NNRat.ofNat it.value)
            (totalValue rest g_rest * NNRat.ofNat it.weight)
            (totalWeight rest xs' * NNRat.ofNat it.value))
          have hr_dist := NNRat.add_le_add
            (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.add_mul_right_distrib_equiv
              (g0 * NNRat.ofNat it.value) (totalValue rest g_rest) (NNRat.ofNat it.weight))))
            (NNRat.le_of_equiv (NNRat.equiv_symm (NNRat.add_mul_right_distrib_equiv
              (x * NNRat.ofNat it.weight) (totalWeight rest xs') (NNRat.ofNat it.value))))
          exact NNRat.le_trans hl_dist
            (NNRat.le_trans hl_rearr (NNRat.le_trans hcomb (NNRat.le_trans hr_rearr hr_dist)))

/-- **Fractional Knapsack Optimality Theorem (Dantzig 1957)**:
    For any capacity `W : Nat` and list of items `items` sorted in non-increasing order of
    value-to-weight ratio (`RatioSorted items`):
    1. `greedyKnapsack W items` is feasible (`Feasible W items (greedyKnapsack W items)`), and
    2. for every feasible fractional allocation `xs` (`Feasible W items xs`),
       `totalValue items xs ≤ totalValue items (greedyKnapsack W items)`. -/
theorem fractional_knapsack_optimal (W : Nat) (items : List Item) (hsort : RatioSorted items) :
    Feasible W items (greedyKnapsack W items) ∧
    ∀ xs : List NNRat, Feasible W items xs →
      totalValue items xs ≤ totalValue items (greedyKnapsack W items) := by
  refine ⟨greedyKnapsack_feasible W items, ?_⟩
  intro xs ⟨hlen, hle1, hwt⟩
  by_cases hfit : sumWeights items ≤ W
  · exact greedyKnapsack_optimal_of_fits W items hfit xs hlen hle1
  · have hlt : W < sumWeights items := by omega
    obtain ⟨piv, _, hcap, hdual⟩ := greedyKnapsack_duality_lemma items hsort W hlt
    have hineq := hdual xs hlen hle1
    have hwt_le_g : totalWeight items xs ≤ totalWeight items (greedyKnapsack W items) :=
      NNRat.le_trans hwt hcap
    have hwt_mul :
        totalWeight items xs * NNRat.ofNat piv.value ≤
          totalWeight items (greedyKnapsack W items) * NNRat.ofNat piv.value :=
      NNRat.mul_le_mul_right _ hwt_le_g
    have hstep :
        totalValue items xs * NNRat.ofNat piv.weight +
          totalWeight items (greedyKnapsack W items) * NNRat.ofNat piv.value ≤
        totalValue items (greedyKnapsack W items) * NNRat.ofNat piv.weight +
          totalWeight items (greedyKnapsack W items) * NNRat.ofNat piv.value :=
      NNRat.le_trans hineq (NNRat.add_le_add (NNRat.le_refl _) hwt_mul)
    have hcancel := NNRat.le_of_add_le_add_right hstep
    exact NNRat.le_of_mul_le_mul_ofNat_right piv.weight_pos hcancel

end Algorithms.FractionalKnapsack

#print axioms Algorithms.FractionalKnapsack.greedyKnapsack_feasible
#print axioms Algorithms.FractionalKnapsack.greedyKnapsack_duality_lemma
#print axioms Algorithms.FractionalKnapsack.fractional_knapsack_optimal

