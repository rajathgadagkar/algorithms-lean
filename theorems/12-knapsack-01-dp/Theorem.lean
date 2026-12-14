namespace Algorithms.Knapsack01DP

/-- A 0/1 Knapsack item with a nonnegative integer weight and value. -/
structure Item where
  weight : Nat
  value : Nat
  deriving Repr, DecidableEq

/-- `Sublist sub items` holds when `sub` is a subset of `items` preserving list order
    (each item is taken at most once). -/
inductive Sublist : List Item → List Item → Prop where
  | nil : Sublist [] []
  | skip {sub items : List Item} (x : Item) : Sublist sub items → Sublist sub (x :: items)
  | take {sub items : List Item} (x : Item) : Sublist sub items → Sublist (x :: sub) (x :: items)

/-- Total weight of a selected list of items. -/
def totalWeight : List Item → Nat
  | [] => 0
  | x :: xs => x.weight + totalWeight xs

/-- Total value of a selected list of items. -/
def totalValue : List Item → Nat
  | [] => 0
  | x :: xs => x.value + totalValue xs

/-- The empty selection is a sublist of any item list. -/
theorem Sublist.nil_left : ∀ (items : List Item), Sublist [] items
  | [] => .nil
  | x :: xs => .skip x (Sublist.nil_left xs)

/-- Bellman's 1957 dynamic programming recurrence for the 0/1 Knapsack problem. -/
def knapsackDP : List Item → Nat → Nat
  | [], _ => 0
  | item :: rest, cap =>
    if item.weight ≤ cap then
      max (knapsackDP rest cap) (item.value + knapsackDP rest (cap - item.weight))
    else
      knapsackDP rest cap

/-- Constructive witness extraction returning an optimal feasible subset of items. -/
def knapsackWitness : List Item → Nat → List Item
  | [], _ => []
  | item :: rest, cap =>
    if item.weight ≤ cap then
      let without := knapsackDP rest cap
      let withItem := item.value + knapsackDP rest (cap - item.weight)
      if withItem ≥ without then
        item :: knapsackWitness rest (cap - item.weight)
      else
        knapsackWitness rest cap
    else
      knapsackWitness rest cap

/-- Monotonicity of `knapsackDP` in the capacity argument. -/
theorem knapsackDP_mono : ∀ (items : List Item) {cap₁ cap₂ : Nat},
    cap₁ ≤ cap₂ → knapsackDP items cap₁ ≤ knapsackDP items cap₂
  | [], _, _, _ => Nat.le_refl 0
  | item :: rest, cap₁, cap₂, hcap => by
    simp only [knapsackDP]
    split
    · rename_i h1
      have h2 : item.weight ≤ cap₂ := Nat.le_trans h1 hcap
      simp only [h2, ↓reduceIte]
      have ih1 := knapsackDP_mono rest hcap
      have ih2 := knapsackDP_mono rest (Nat.sub_le_sub_right hcap item.weight)
      omega
    · split
      · have ih1 := knapsackDP_mono rest hcap
        omega
      · exact knapsackDP_mono rest hcap

/-- The extracted witness is a valid sublist of the input items. -/
theorem knapsackWitness_sublist : ∀ (items : List Item) (cap : Nat),
    Sublist (knapsackWitness items cap) items
  | [], _ => .nil
  | item :: rest, cap => by
    simp only [knapsackWitness]
    split
    · split
      · exact .take item (knapsackWitness_sublist rest (cap - item.weight))
      · exact .skip item (knapsackWitness_sublist rest cap)
    · exact .skip item (knapsackWitness_sublist rest cap)

/-- The extracted witness respects the capacity constraint. -/
theorem knapsackWitness_weight : ∀ (items : List Item) (cap : Nat),
    totalWeight (knapsackWitness items cap) ≤ cap
  | [], _ => Nat.zero_le _
  | item :: rest, cap => by
    simp only [knapsackWitness]
    split
    · rename_i hw
      split
      · simp only [totalWeight]
        have ih := knapsackWitness_weight rest (cap - item.weight)
        omega
      · exact knapsackWitness_weight rest cap
    · exact knapsackWitness_weight rest cap

/-- The extracted witness attains the exact value computed by `knapsackDP`. -/
theorem knapsackWitness_value : ∀ (items : List Item) (cap : Nat),
    totalValue (knapsackWitness items cap) = knapsackDP items cap
  | [], _ => rfl
  | item :: rest, cap => by
    simp only [knapsackWitness, knapsackDP]
    split
    · split
      · simp only [totalValue]
        have ih := knapsackWitness_value rest (cap - item.weight)
        omega
      · have ih := knapsackWitness_value rest cap
        omega
    · exact knapsackWitness_value rest cap

/-- Exact optimality of Bellman's 0/1 Knapsack DP:
    no feasible sublist can achieve a higher total value than `knapsackDP items cap`. -/
theorem knapsackDP_optimal : ∀ (items sub : List Item) (cap : Nat),
    Sublist sub items → totalWeight sub ≤ cap → totalValue sub ≤ knapsackDP items cap
  | [], sub, cap, hsub, _ => by
    cases hsub
    exact Nat.le_refl 0
  | item :: rest, sub, cap, hsub, hwt => by
    simp only [knapsackDP]
    cases hsub with
    | skip _ hsub' =>
      have ih := knapsackDP_optimal rest sub cap hsub' hwt
      split <;> omega
    | take _ hsub' =>
      rename_i sub'
      simp only [totalWeight] at hwt
      simp only [totalValue]
      have hw : item.weight ≤ cap := by omega
      simp only [hw, ↓reduceIte]
      have hwt' : totalWeight sub' ≤ cap - item.weight := by omega
      have ih := knapsackDP_optimal rest sub' (cap - item.weight) hsub' hwt'
      omega

/-- Combined correctness theorem for 0/1 Knapsack DP: feasibility, witness attainment, and exact optimality. -/
theorem knapsack_dp_correct (items : List Item) (cap : Nat) :
    Sublist (knapsackWitness items cap) items ∧
    totalWeight (knapsackWitness items cap) ≤ cap ∧
    totalValue (knapsackWitness items cap) = knapsackDP items cap ∧
    (∀ sub, Sublist sub items → totalWeight sub ≤ cap → totalValue sub ≤ knapsackDP items cap) :=
  ⟨knapsackWitness_sublist items cap,
   knapsackWitness_weight items cap,
   knapsackWitness_value items cap,
   fun sub hsub hwt => knapsackDP_optimal items sub cap hsub hwt⟩

#print axioms knapsackDP_mono
#print axioms knapsackWitness_sublist
#print axioms knapsackWitness_weight
#print axioms knapsackWitness_value
#print axioms knapsackDP_optimal
#print axioms knapsack_dp_correct

end Algorithms.Knapsack01DP
