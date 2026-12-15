/-
  Theorem 98: 0/1 Knapsack Modified Greedy 1/2-Approximation
  (Sahni 1975, Ibarra–Kim 1975)

  Pure Lean 4 (zero external dependencies, zero sorry).
  Formalizes 0/1 Knapsack items with `0 < weight ≤ W` sorted in non-increasing
  value-to-weight ratio (`v_i * w_j ≥ v_j * w_i`), the greedy prefix + overflow split,
  and the modified greedy algorithm `approxKnapsack := max greedyPrefixVal maxSingleVal`.
  Proves via exact cross-multiplied integer arithmetic (zero floating-point):
    1. Prefix + Overflow Upper Bound: `totalValue sub ≤ greedyPrefixVal W items + overflowVal W items`
       for every feasible sublist `sub`.
    2. 1/2-Approximation Guarantee: `totalValue sub ≤ 2 * approxKnapsack items W`
       for every feasible 0/1 Knapsack solution `sub`.
-/

namespace Algorithms.KnapsackGreedy

/-- A 0/1 Knapsack item with weight and value. -/
structure Item where
  weight : Nat
  value : Nat
  deriving DecidableEq

/-- Total weight of a list of items. -/
def totalWeight : List Item → Nat
  | [] => 0
  | x :: xs => x.weight + totalWeight xs

/-- Total value of a list of items. -/
def totalValue : List Item → Nat
  | [] => 0
  | x :: xs => x.value + totalValue xs

theorem totalWeight_append (l₁ l₂ : List Item) :
    totalWeight (l₁ ++ l₂) = totalWeight l₁ + totalWeight l₂ := by
  induction l₁ with
  | nil => simp [totalWeight]
  | cons x xs ih => simp [totalWeight, ih]; omega

theorem totalValue_append (l₁ l₂ : List Item) :
    totalValue (l₁ ++ l₂) = totalValue l₁ + totalValue l₂ := by
  induction l₁ with
  | nil => simp [totalValue]
  | cons x xs ih => simp [totalValue, ih]; omega

/-- All items have strictly positive weight at most the knapsack capacity `W`. -/
def ValidItems (W : Nat) (items : List Item) : Prop :=
  ∀ x ∈ items, 0 < x.weight ∧ x.weight ≤ W

/-- Items are sorted in non-increasing order of value-to-weight ratio,
    expressed without division via cross-multiplication: `v_i * w_j ≥ v_j * w_i`. -/
def RatioSorted : List Item → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.value * y.weight ≥ y.value * x.weight) ∧ RatioSorted xs

/-- Order-preserving sublist relation (subset of items). -/
inductive Sublist : List Item → List Item → Prop where
  | nil : Sublist [] []
  | cons (a : Item) {l₁ l₂ : List Item} : Sublist l₁ l₂ → Sublist l₁ (a :: l₂)
  | cons₂ (a : Item) {l₁ l₂ : List Item} : Sublist l₁ l₂ → Sublist (a :: l₁) (a :: l₂)

theorem sublist_mem {l₁ l₂ : List Item} (h : Sublist l₁ l₂) :
    ∀ x ∈ l₁, x ∈ l₂ := by
  induction h with
  | nil => intro _ hx; cases hx
  | cons a _ ih => intro x hx; exact List.Mem.tail a (ih x hx)
  | cons₂ a _ ih =>
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (ih x h')

theorem sublist_totalValue_le {l₁ l₂ : List Item} (h : Sublist l₁ l₂) :
    totalValue l₁ ≤ totalValue l₂ := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons _ _ ih => simp only [totalValue]; omega
  | cons₂ _ _ ih => simp only [totalValue]; omega

/-- Every sublist of `l₁ ++ l₂` splits into sublists of `l₁` and `l₂` preserving
    total weight and total value. -/
theorem sublist_append_split {sub l₁ l₂ : List Item} (h : Sublist sub (l₁ ++ l₂)) :
    ∃ sub₁ sub₂, Sublist sub₁ l₁ ∧ Sublist sub₂ l₂ ∧
      totalWeight sub = totalWeight sub₁ + totalWeight sub₂ ∧
      totalValue sub = totalValue sub₁ + totalValue sub₂ := by
  induction l₁ generalizing sub with
  | nil =>
    exact ⟨[], sub, Sublist.nil, h, by simp [totalWeight], by simp [totalValue]⟩
  | cons a rest ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ h' =>
      obtain ⟨s1, s2, hs1, hs2, hw, hv⟩ := ih h'
      exact ⟨s1, s2, Sublist.cons a hs1, hs2, hw, hv⟩
    | cons₂ _ h' =>
      obtain ⟨s1, s2, hs1, hs2, hw, hv⟩ := ih h'
      exact ⟨a :: s1, s2, Sublist.cons₂ a hs1, hs2,
        by simp only [totalWeight]; omega,
        by simp only [totalValue]; omega⟩

/-- Every sublist `sub` of `pref` has a complementary sublist `missing` of `pref`
    whose weight and value sum with `sub` to those of `pref`. -/
theorem sublist_complement {sub pref : List Item} (h : Sublist sub pref) :
    ∃ missing, Sublist missing pref ∧
      totalWeight pref = totalWeight sub + totalWeight missing ∧
      totalValue pref = totalValue sub + totalValue missing := by
  induction h with
  | nil => exact ⟨[], Sublist.nil, rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨m, hm, hw, hv⟩ := ih
    exact ⟨a :: m, Sublist.cons₂ a hm,
      by simp only [totalWeight]; omega,
      by simp only [totalValue]; omega⟩
  | cons₂ a _ ih =>
    obtain ⟨m, hm, hw, hv⟩ := ih
    exact ⟨m, Sublist.cons a hm,
      by simp only [totalWeight]; omega,
      by simp only [totalValue]; omega⟩

/-- A feasible 0/1 Knapsack solution is a sublist of `items` with total weight `≤ W`. -/
def Feasible (W : Nat) (items sub : List Item) : Prop :=
  Sublist sub items ∧ totalWeight sub ≤ W

/-- Greedy prefix taking items in order until the first item that does not fit
    in the remaining capacity (the overflow item). -/
def greedySplit (W : Nat) : List Item → List Item × Option Item
  | [] => ([], none)
  | x :: xs =>
    if x.weight ≤ W then
      let res := greedySplit (W - x.weight) xs
      (x :: res.1, res.2)
    else
      ([], some x)

/-- Total value of the greedy prefix. -/
def greedyPrefixVal (W : Nat) (items : List Item) : Nat :=
  totalValue (greedySplit W items).1

/-- Value of the first overflow item (0 if all items fit). -/
def overflowVal (W : Nat) (items : List Item) : Nat :=
  match (greedySplit W items).2 with
  | none => 0
  | some x => x.value

/-- Maximum value of any single item in `items`. -/
def maxSingleVal : List Item → Nat
  | [] => 0
  | x :: xs => max x.value (maxSingleVal xs)

/-- Modified greedy 0/1 Knapsack algorithm (Sahni / Ibarra–Kim):
    takes the better of the greedy prefix and the best single item. -/
def approxKnapsack (items : List Item) (W : Nat) : Nat :=
  max (greedyPrefixVal W items) (maxSingleVal items)

theorem le_maxSingleVal {items : List Item} {x : Item} (hx : x ∈ items) :
    x.value ≤ maxSingleVal items := by
  induction items with
  | nil => cases hx
  | cons a rest ih =>
    simp only [maxSingleVal]
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Structural specification of `greedySplit`. -/
theorem greedySplit_spec (W : Nat) (items : List Item) :
    match greedySplit W items with
    | (pref, none) => pref = items ∧ totalWeight items ≤ W
    | (pref, some k) =>
      ∃ suffix, items = pref ++ k :: suffix ∧
        totalWeight pref ≤ W ∧ W < totalWeight pref + k.weight := by
  induction items generalizing W with
  | nil =>
    simp [greedySplit, totalWeight]
  | cons x xs ih =>
    by_cases hfit : x.weight ≤ W
    · simp only [greedySplit, hfit, ↓reduceIte]
      have hrec := ih (W - x.weight)
      cases hsplit : greedySplit (W - x.weight) xs with
      | mk pref ov =>
        rw [hsplit] at hrec
        cases ov with
        | none =>
          obtain ⟨rfl, hw⟩ := hrec
          exact ⟨rfl, by simp only [totalWeight]; omega⟩
        | some k =>
          obtain ⟨suffix, heq, hle, hgt⟩ := hrec
          refine ⟨suffix, ?_, ?_, ?_⟩
          · simp [heq]
          · simp only [totalWeight]; omega
          · simp only [totalWeight]; omega
    · simp only [greedySplit, hfit, ↓reduceIte]
      refine ⟨xs, rfl, by simp [totalWeight], by simp only [totalWeight]; omega⟩

/-- Ratio bounds induced by `RatioSorted` around any pivot item `k`. -/
theorem ratioSorted_pivot {pref suffix : List Item} {k : Item}
    (hsort : RatioSorted (pref ++ k :: suffix)) :
    (∀ p ∈ pref, p.value * k.weight ≥ k.value * p.weight) ∧
    (∀ s ∈ k :: suffix, k.value * s.weight ≥ s.value * k.weight) := by
  induction pref with
  | nil =>
    simp only [List.nil_append] at hsort
    refine ⟨(fun _ h => nomatch h), ?_⟩
    intro s hs
    cases hs with
    | head => exact Nat.le_refl _
    | tail _ h' => exact hsort.1 s h'
  | cons p ps ih =>
    simp only [List.cons_append] at hsort
    have ⟨hpref, hsuf⟩ := ih hsort.2
    refine ⟨?_, hsuf⟩
    intro x hx
    cases hx with
    | head =>
      have hkmem : k ∈ ps ++ k :: suffix := List.mem_append_right ps (List.Mem.head suffix)
      exact hsort.1 k hkmem
    | tail _ h' => exact hpref x h'

/-- Summing cross-multiplied lower ratio bounds over a list. -/
theorem sum_ratio_ge {xs : List Item} {v w : Nat}
    (h : ∀ x ∈ xs, x.value * w ≥ v * x.weight) :
    totalValue xs * w ≥ v * totalWeight xs := by
  induction xs with
  | nil => simp [totalValue, totalWeight]
  | cons x rest ih =>
    simp only [totalValue, totalWeight, Nat.add_mul, Nat.mul_add]
    have hx := h x (List.Mem.head rest)
    have hr := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

/-- Summing cross-multiplied upper ratio bounds over a list. -/
theorem sum_ratio_le {xs : List Item} {v w : Nat}
    (h : ∀ x ∈ xs, v * x.weight ≥ x.value * w) :
    v * totalWeight xs ≥ totalValue xs * w := by
  induction xs with
  | nil => simp [totalValue, totalWeight]
  | cons x rest ih =>
    simp only [totalValue, totalWeight, Nat.add_mul, Nat.mul_add]
    have hx := h x (List.Mem.head rest)
    have hr := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

/-- Theorem 1 (Prefix + Overflow Upper Bound):
    For any ratio-sorted list of valid items and any feasible 0/1 Knapsack solution `sub`,
    `totalValue sub ≤ greedyPrefixVal W items + overflowVal W items`. -/
theorem prefix_overflow_upper_bound {W : Nat} {items sub : List Item}
    (hvalid : ValidItems W items)
    (hsort : RatioSorted items)
    (hfeas : Feasible W items sub) :
    totalValue sub ≤ greedyPrefixVal W items + overflowVal W items := by
  unfold greedyPrefixVal overflowVal
  have hspec := greedySplit_spec W items
  cases hsplit : greedySplit W items with
  | mk pref ov =>
    rw [hsplit] at hspec
    cases ov with
    | none =>
      obtain ⟨rfl, _⟩ := hspec
      simp only [Nat.add_zero]
      exact sublist_totalValue_le hfeas.1
    | some k =>
      obtain ⟨suffix, heq, _, hgt⟩ := hspec
      subst heq
      have ⟨hpref_ratio, hsuf_ratio⟩ := ratioSorted_pivot hsort
      obtain ⟨sub₁, sub₂, hsub₁, hsub₂, hw_split, hv_split⟩ := sublist_append_split hfeas.1
      obtain ⟨missing, hmiss, hw_pref, hv_pref⟩ := sublist_complement hsub₁
      have hk_mem : k ∈ pref ++ k :: suffix := List.mem_append_right pref (List.Mem.head suffix)
      have hk_pos : 0 < k.weight := (hvalid k hk_mem).1
      -- Every item in `missing` is in `pref`, so its ratio is ≥ k's ratio.
      have hmiss_sum : totalValue missing * k.weight ≥ k.value * totalWeight missing :=
        sum_ratio_ge (fun x hx => hpref_ratio x (sublist_mem hmiss x hx))
      -- Every item in `sub₂` is in `k :: suffix`, so its ratio is ≤ k's ratio.
      have hsub₂_sum : k.value * totalWeight sub₂ ≥ totalValue sub₂ * k.weight :=
        sum_ratio_le (fun x hx => hsuf_ratio x (sublist_mem hsub₂ x hx))
      -- Weight bound: totalWeight sub₂ ≤ totalWeight missing + k.weight.
      have hw_sub₂ : totalWeight sub₂ ≤ totalWeight missing + k.weight := by
        have hfw := hfeas.2
        omega
      -- Cross-multiplied chain: totalValue sub₂ * k.weight ≤ (totalValue missing + k.value) * k.weight.
      have hmul_le : k.value * totalWeight sub₂ ≤ k.value * (totalWeight missing + k.weight) :=
        Nat.mul_le_mul_left k.value hw_sub₂
      have hchain : totalValue sub₂ * k.weight ≤ (totalValue missing + k.value) * k.weight := by
        rw [Nat.add_mul]
        rw [Nat.mul_add] at hmul_le
        omega
      -- Cancel k.weight > 0.
      have hval_sub₂ : totalValue sub₂ ≤ totalValue missing + k.value :=
        Nat.le_of_mul_le_mul_right hchain hk_pos
      dsimp only
      omega

/-- Theorem 2 (0/1 Knapsack Modified Greedy 1/2-Approximation):
    For any ratio-sorted list of valid items and EVERY feasible 0/1 Knapsack solution `sub`,
    `totalValue sub ≤ 2 * approxKnapsack items W`. -/
theorem knapsack_half_approx {W : Nat} {items sub : List Item}
    (hvalid : ValidItems W items)
    (hsort : RatioSorted items)
    (hfeas : Feasible W items sub) :
    totalValue sub ≤ 2 * approxKnapsack items W := by
  have hub := prefix_overflow_upper_bound hvalid hsort hfeas
  have hov_le : overflowVal W items ≤ maxSingleVal items := by
    unfold overflowVal
    have hspec := greedySplit_spec W items
    cases hsplit : greedySplit W items with
    | mk pref ov =>
      rw [hsplit] at hspec
      cases ov with
      | none => exact Nat.zero_le _
      | some k =>
        obtain ⟨suffix, heq, _, _⟩ := hspec
        have hk_mem : k ∈ items := by
          rw [heq]
          exact List.mem_append_right pref (List.Mem.head suffix)
        exact le_maxSingleVal hk_mem
  unfold approxKnapsack
  have h1 : greedyPrefixVal W items ≤ max (greedyPrefixVal W items) (maxSingleVal items) :=
    Nat.le_max_left _ _
  have h2 : maxSingleVal items ≤ max (greedyPrefixVal W items) (maxSingleVal items) :=
    Nat.le_max_right _ _
  omega

#print axioms greedySplit_spec
#print axioms prefix_overflow_upper_bound
#print axioms knapsack_half_approx

end Algorithms.KnapsackGreedy
