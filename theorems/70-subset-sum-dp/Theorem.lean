namespace Algorithms.SubsetSumDP

/-- Order-preserving sublist relation (`sub` is obtained by deleting zero or more elements from `xs`). -/
inductive Sublist : List α → List α → Prop where
  | nil : Sublist [] []
  | cons (x : α) {xs ys : List α} : Sublist xs ys → Sublist xs (x :: ys)
  | cons2 (x : α) {xs ys : List α} : Sublist xs ys → Sublist (x :: xs) (x :: ys)

/-- Sum of all elements in a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Dynamic programming decision procedure for the Subset Sum problem. -/
def subsetSumDP : List Nat → Nat → Bool
  | [], target => target == 0
  | x :: xs, target =>
    subsetSumDP xs target || (decide (x ≤ target) && subsetSumDP xs (target - x))

/-- Constructive dynamic programming witness extractor for Subset Sum. -/
def subsetSumWitness : List Nat → Nat → Option (List Nat)
  | [], target => if target == 0 then some [] else none
  | x :: xs, target =>
    match subsetSumWitness xs target with
    | some sub => some sub
    | none =>
      if x ≤ target then
        match subsetSumWitness xs (target - x) with
        | some sub => some (x :: sub)
        | none => none
      else
        none

/-- **Witness Soundness**:
    Whenever `subsetSumWitness xs target = some sub`, `sub` is a valid sublist of `xs`
    whose elements sum to `target`. -/
theorem subsetSumWitness_sound (xs : List Nat) :
    ∀ target sub, subsetSumWitness xs target = some sub →
      Sublist sub xs ∧ sumList sub = target := by
  induction xs with
  | nil =>
    intro target sub h
    unfold subsetSumWitness at h
    split at h
    · rename_i ht
      have ht0 : target = 0 := by simpa using ht
      have hsub : sub = [] := (Option.some.inj h).symm
      subst ht0
      subst hsub
      exact ⟨Sublist.nil, rfl⟩
    · contradiction
  | cons x xs ih =>
    intro target sub h
    unfold subsetSumWitness at h
    cases h1 : subsetSumWitness xs target with
    | some s =>
      rw [h1] at h
      have hsub : s = sub := Option.some.inj h
      subst hsub
      have ⟨hsl, hsum⟩ := ih target s h1
      exact ⟨Sublist.cons x hsl, hsum⟩
    | none =>
      rw [h1] at h
      dsimp only at h
      split at h
      · rename_i hle
        cases h2 : subsetSumWitness xs (target - x) with
        | none =>
          rw [h2] at h
          contradiction
        | some s =>
          rw [h2] at h
          have hsub : x :: s = sub := Option.some.inj h
          subst hsub
          have ⟨hsl, hsum⟩ := ih (target - x) s h2
          refine ⟨Sublist.cons2 x hsl, ?_⟩
          simp only [sumList]
          omega
      · contradiction

/-- Exact agreement between `subsetSumWitness.isSome` and `subsetSumDP`. -/
theorem subsetSumWitness_isSome_eq_dp (xs : List Nat) :
    ∀ target, (subsetSumWitness xs target).isSome = subsetSumDP xs target := by
  induction xs with
  | nil =>
    intro target
    unfold subsetSumWitness subsetSumDP
    cases h : (target == 0) <;> simp
  | cons x xs ih =>
    intro target
    unfold subsetSumWitness subsetSumDP
    have ih1 := ih target
    have ih2 := ih (target - x)
    cases h1 : subsetSumWitness xs target with
    | some s =>
      rw [h1] at ih1
      simp [← ih1]
    | none =>
      rw [h1] at ih1
      simp only [Option.isSome_none] at ih1
      rw [← ih1, Bool.false_or]
      by_cases hle : x ≤ target
      · simp only [hle, ite_true, decide_true, Bool.true_and]
        cases h2 : subsetSumWitness xs (target - x) with
        | some s =>
          rw [h2] at ih2
          simp [← ih2]
        | none =>
          rw [h2] at ih2
          simp [← ih2]
      · simp [hle]

/-- Completeness of `subsetSumDP`: every valid sublist summing to `target` causes
    `subsetSumDP xs target = true`. -/
theorem subsetSumDP_complete {xs sub : List Nat} (hsl : Sublist sub xs) :
    subsetSumDP xs (sumList sub) = true := by
  induction hsl with
  | nil =>
    simp [sumList, subsetSumDP]
  | cons x _ ih =>
    unfold subsetSumDP
    rw [ih, Bool.true_or]
  | @cons2 x sub' xs' _ ih =>
    unfold subsetSumDP
    simp only [sumList]
    have hle : x ≤ x + sumList sub' := Nat.le_add_right x (sumList sub')
    have hsub : x + sumList sub' - x = sumList sub' := by omega
    rw [hsub, ih]
    simp [hle]

/-- **Exact Decidability of Subset Sum DP**:
    `subsetSumDP xs target = true` if and only if there exists a sublist `sub` of `xs`
    with `sumList sub = target`. -/
theorem subsetSumDP_iff (xs : List Nat) (target : Nat) :
    subsetSumDP xs target = true ↔ ∃ sub, Sublist sub xs ∧ sumList sub = target := by
  constructor
  · intro hdp
    have his : (subsetSumWitness xs target).isSome = true := by
      rw [subsetSumWitness_isSome_eq_dp, hdp]
    cases hw : subsetSumWitness xs target with
    | none =>
      rw [hw] at his
      contradiction
    | some sub =>
      exact ⟨sub, subsetSumWitness_sound xs target sub hw⟩
  · intro ⟨sub, hsl, hsum⟩
    subst hsum
    exact subsetSumDP_complete hsl

/-- **Witness Existence Equivalence**:
    `subsetSumWitness xs target` returns `some _` if and only if there exists a sublist
    `sub` of `xs` with `sumList sub = target`. -/
theorem subsetSumWitness_isSome_iff (xs : List Nat) (target : Nat) :
    (subsetSumWitness xs target).isSome = true ↔ ∃ sub, Sublist sub xs ∧ sumList sub = target := by
  rw [subsetSumWitness_isSome_eq_dp, subsetSumDP_iff]

end Algorithms.SubsetSumDP

#print axioms Algorithms.SubsetSumDP.subsetSumWitness_sound
#print axioms Algorithms.SubsetSumDP.subsetSumWitness_isSome_eq_dp
#print axioms Algorithms.SubsetSumDP.subsetSumDP_iff
#print axioms Algorithms.SubsetSumDP.subsetSumWitness_isSome_iff
