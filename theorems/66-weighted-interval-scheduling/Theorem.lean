namespace Algorithms.WeightedIntervalScheduling

/-- A weighted interval with start time, finish time, and non-negative weight. -/
structure Interval where
  start : Nat
  finish : Nat
  weight : Nat
  deriving DecidableEq, Repr

/-- Two intervals are compatible if one finishes at or before the other starts. -/
def Compatible (a b : Interval) : Prop :=
  a.finish ≤ b.start ∨ b.finish ≤ a.start

/-- The first `n` intervals are sorted in non-decreasing order of finish time. -/
def SortedByFinish (iv : Nat → Interval) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → (iv i).finish ≤ (iv j).finish

/-- Every interval among the first `n` has positive duration (`start < finish`). -/
def PositiveDuration (iv : Nat → Interval) (n : Nat) : Prop :=
  ∀ i, i < n → (iv i).start < (iv i).finish

/-- Total weight of a list of interval indices. -/
def totalWeight (iv : Nat → Interval) : List Nat → Nat
  | [] => 0
  | i :: rest => (iv i).weight + totalWeight iv rest

/-- Pairwise predicate on a list (pure Lean 4 core). -/
inductive Pairwise (R : α → α → Prop) : List α → Prop where
  | nil : Pairwise R []
  | cons {a : α} {l : List α} : (∀ b ∈ l, R a b) → Pairwise R l → Pairwise R (a :: l)

/-- No duplicate elements in a list. -/
def Nodup (l : List α) : Prop :=
  Pairwise (fun a b => a ≠ b) l

/-- A valid schedule over the first `n` intervals: indices `< n`, no duplicates,
    and pairwise compatible. -/
def ValidSchedule (iv : Nat → Interval) (n : Nat) (S : List Nat) : Prop :=
  (∀ i ∈ S, i < n) ∧ Nodup S ∧ Pairwise (fun i j => Compatible (iv i) (iv j)) S

/-- Helper for `prevCompat`: largest `m ≤ k` such that `(iv (m - 1)).finish ≤ s` (or 0). -/
def prevCompatAux (iv : Nat → Interval) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (iv k).finish ≤ s then k + 1 else prevCompatAux iv s k

/-- Number of intervals before index `j` that finish at or before `(iv j).start`. -/
def prevCompat (iv : Nat → Interval) (j : Nat) : Nat :=
  prevCompatAux iv (iv j).start j

theorem prevCompatAux_le (iv : Nat → Interval) (s : Nat) :
    ∀ k, prevCompatAux iv s k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold prevCompatAux
    split
    · exact Nat.le_refl (k + 1)
    · exact Nat.le_trans (prevCompatAux_le iv s k) (Nat.le_succ k)

theorem prevCompat_le (iv : Nat → Interval) (j : Nat) :
    prevCompat iv j ≤ j :=
  prevCompatAux_le iv (iv j).start j

theorem prevCompatAux_compat (iv : Nat → Interval) (n s : Nat)
    (hsort : SortedByFinish iv n) :
    ∀ k, k ≤ n → ∀ i, i < prevCompatAux iv s k → (iv i).finish ≤ s
  | 0, _, _, hi => by simp [prevCompatAux] at hi
  | k + 1, hk, i, hi => by
    unfold prevCompatAux at hi
    split at hi
    · rename_i hle
      have hik : i ≤ k := Nat.le_of_lt_succ hi
      have hkn : k < n := hk
      exact Nat.le_trans (hsort i k hik hkn) hle
    · exact prevCompatAux_compat iv n s hsort k (Nat.le_trans (Nat.le_succ k) hk) i hi

theorem prevCompat_compat (iv : Nat → Interval) (n j : Nat)
    (hsort : SortedByFinish iv n) (hj : j < n) :
    ∀ i, i < prevCompat iv j → (iv i).finish ≤ (iv j).start :=
  prevCompatAux_compat iv n (iv j).start hsort j (Nat.le_of_lt hj)

theorem prevCompatAux_complete (iv : Nat → Interval) (s : Nat) :
    ∀ k i, prevCompatAux iv s k ≤ i → i < k → s < (iv i).finish
  | 0, _, _, hi => by omega
  | k + 1, i, hlo, hhi => by
    unfold prevCompatAux at hlo
    split at hlo
    · omega
    · rename_i hnot
      by_cases hik : i = k
      · subst hik; omega
      · exact prevCompatAux_complete iv s k i hlo (by omega)

theorem prevCompat_complete (iv : Nat → Interval) (j i : Nat)
    (hlo : prevCompat iv j ≤ i) (hhi : i < j) :
    (iv j).start < (iv i).finish :=
  prevCompatAux_complete iv (iv j).start j i hlo hhi

/-- Dynamic programming value: maximum total weight of a compatible schedule
    using intervals from `{0, ..., n - 1}`. -/
def wisDP (iv : Nat → Interval) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let p := prevCompat iv k
    Nat.max (wisDP iv k) ((iv k).weight + wisDP iv p)
termination_by k => k
decreasing_by
  · omega
  · have := prevCompat_le iv k; omega

/-- Constructive witness extractor returning a list of interval indices achieving `wisDP`. -/
def wisWitness (iv : Nat → Interval) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let p := prevCompat iv k
    if wisDP iv k < (iv k).weight + wisDP iv p then
      k :: wisWitness iv p
    else
      wisWitness iv k
termination_by k => k
decreasing_by
  · have := prevCompat_le iv k; omega
  · omega

/-- Every index returned by `wisWitness iv n` is strictly less than `n`. -/
theorem wisWitness_lt (iv : Nat → Interval) :
    ∀ n, ∀ i ∈ wisWitness iv n, i < n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro i hi
      rw [wisWitness] at hi
      contradiction
    | succ k =>
      intro i hi
      rw [wisWitness] at hi
      split at hi
      · cases hi with
        | head => exact Nat.lt_succ_self k
        | tail _ hmem =>
          have hp : prevCompat iv k ≤ k := prevCompat_le iv k
          have hlt : i < prevCompat iv k := ih (prevCompat iv k) (by omega) i hmem
          omega
      · have hlt : i < k := ih k (Nat.lt_succ_self k) i hi
        omega

/-- The total weight of `wisWitness iv n` equals `wisDP iv n`. -/
theorem wisWitness_weight (iv : Nat → Interval) :
    ∀ n, totalWeight iv (wisWitness iv n) = wisDP iv n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [wisWitness, wisDP, totalWeight]
    | succ k =>
      rw [wisWitness, wisDP]
      split
      · rename_i hlt
        simp only [totalWeight]
        have hp : prevCompat iv k ≤ k := prevCompat_le iv k
        rw [ih (prevCompat iv k) (by omega)]
        simp only [Nat.max_def]
        split <;> omega
      · rename_i hnot
        rw [ih k (Nat.lt_succ_self k)]
        simp only [Nat.max_def]
        split <;> omega

/-- `wisWitness iv n` produces a valid (bounded, duplicate-free, pairwise-compatible) schedule. -/
theorem wisWitness_valid (iv : Nat → Interval) (n : Nat)
    (hsort : SortedByFinish iv n) :
    ValidSchedule iv n (wisWitness iv n) := by
  have aux : ∀ m, m ≤ n → ValidSchedule iv m (wisWitness iv m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        rw [wisWitness]
        exact ⟨fun _ h => by contradiction, Pairwise.nil, Pairwise.nil⟩
      | succ k =>
        rw [wisWitness]
        split
        · have hp : prevCompat iv k ≤ k := prevCompat_le iv k
          have hsub := ih (prevCompat iv k) (by omega) (by omega)
          rcases hsub with ⟨hbound, hnodup, hcompat⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            cases hi with
            | head => exact Nat.lt_succ_self k
            | tail _ hmem =>
              have := hbound i hmem
              omega
          · apply Pairwise.cons
            · intro b hb
              have := hbound b hb
              omega
            · exact hnodup
          · apply Pairwise.cons
            · intro b hb
              have hblt : b < prevCompat iv k := hbound b hb
              have hfin : (iv b).finish ≤ (iv k).start :=
                prevCompat_compat iv n k hsort (by omega) b hblt
              exact Or.inr hfin
            · exact hcompat
        · have hsub := ih k (Nat.lt_succ_self k) (by omega)
          rcases hsub with ⟨hbound, hnodup, hcompat⟩
          exact ⟨fun i hi => Nat.lt_succ_of_lt (hbound i hi), hnodup, hcompat⟩
  exact aux n (Nat.le_refl n)

/-! ### Helper Lemmas for Global Optimality -/

/-- Remove all occurrences of `x` from a list `l`. -/
def removeAll (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if a = x then removeAll x l else a :: removeAll x l

theorem mem_removeAll {x y : Nat} {l : List Nat} :
    y ∈ removeAll x l ↔ y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => simp [removeAll]
  | cons a l ih =>
    unfold removeAll
    by_cases hax : a = x
    · subst hax
      simp only [ite_true, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact absurd h h2
        | inr h => exact ⟨h, h2⟩
    · simp [hax, ih]
      constructor
      · intro h
        cases h with
        | inl h => subst h; exact ⟨Or.inl rfl, hax⟩
        | inr h => exact ⟨Or.inr h.1, h.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ⟨h, h2⟩

theorem pairwise_removeAll {R : Nat → Nat → Prop} {x : Nat} {l : List Nat}
    (hp : Pairwise R l) : Pairwise R (removeAll x l) := by
  induction hp with
  | nil => exact Pairwise.nil
  | cons ha _ ih =>
    unfold removeAll
    split
    · exact ih
    · apply Pairwise.cons
      · intro b hb
        exact ha b (mem_removeAll.mp hb).1
      · exact ih

theorem totalWeight_removeAll_of_not_mem (iv : Nat → Interval) (x : Nat) {l : List Nat}
    (hnot : x ∉ l) : totalWeight iv (removeAll x l) = totalWeight iv l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hax : a ≠ x := fun h => hnot (h ▸ List.Mem.head l)
    have hnot' : x ∉ l := fun h => hnot (List.Mem.tail a h)
    simp [removeAll, hax, totalWeight, ih hnot']

theorem totalWeight_eq_add_removeAll (iv : Nat → Interval) (x : Nat) {l : List Nat}
    (hnodup : Nodup l) (hmem : x ∈ l) :
    totalWeight iv l = (iv x).weight + totalWeight iv (removeAll x l) := by
  induction hnodup with
  | nil => contradiction
  | @cons a l ha hnd ih =>
    cases hmem with
    | head =>
      have hnot : x ∉ l := fun h => ha x h rfl
      simp [removeAll, totalWeight, totalWeight_removeAll_of_not_mem iv x hnot]
    | tail _ hmem' =>
      have hax : a ≠ x := ha x hmem'
      simp [removeAll, hax, totalWeight]
      rw [ih hmem']
      omega

theorem pairwise_symm_mem {R : Nat → Nat → Prop} (hsym : ∀ a b, R a b → R b a)
    {l : List Nat} (hp : Pairwise R l) {x y : Nat}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction hp with
  | nil => contradiction
  | @cons a l ha _ ih =>
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hne
      | tail _ hy' => exact ha y hy'
    | tail _ hx' =>
      cases hy with
      | head => exact hsym y x (ha x hx')
      | tail _ hy' => exact ih hx' hy'

theorem compatible_symm {a b : Interval} (h : Compatible a b) : Compatible b a :=
  h.elim Or.inr Or.inl

theorem compatible_finish_le_start (iv : Nat → Interval) (n i j : Nat)
    (hsort : SortedByFinish iv n) (hpos : PositiveDuration iv n)
    (hij : i < j) (hjn : j < n) (hcompat : Compatible (iv i) (iv j)) :
    (iv i).finish ≤ (iv j).start := by
  cases hcompat with
  | inl h => exact h
  | inr h =>
    have h1 : (iv i).finish ≤ (iv j).finish := hsort i j (Nat.le_of_lt hij) hjn
    have h2 : (iv i).start < (iv i).finish := hpos i (Nat.lt_trans hij hjn)
    omega

/-- **Global Optimality of Weighted Interval Scheduling DP**:
    Every pairwise-compatible schedule over the first `n` intervals has total weight
    at most `wisDP iv n`. -/
theorem wisDP_optimal (iv : Nat → Interval) (n : Nat)
    (hsort : SortedByFinish iv n) (hpos : PositiveDuration iv n) :
    ∀ S, ValidSchedule iv n S → totalWeight iv S ≤ wisDP iv n := by
  have aux : ∀ m, m ≤ n → ∀ S, ValidSchedule iv m S → totalWeight iv S ≤ wisDP iv m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm S hvalid
      rcases hvalid with ⟨hbound, hnodup, hcompat⟩
      cases m with
      | zero =>
        cases S with
        | nil => simp [totalWeight, wisDP]
        | cons i _ =>
          have := hbound i (List.Mem.head _)
          omega
      | succ k =>
        rw [wisDP]
        by_cases hk : k ∈ S
        · let S' := removeAll k S
          have hvalid' : ValidSchedule iv (prevCompat iv k) S' := by
            refine ⟨?_, pairwise_removeAll hnodup, pairwise_removeAll hcompat⟩
            intro i hi
            have ⟨hiS, hik⟩ := mem_removeAll.mp hi
            have hilt : i < k := by
              have := hbound i hiS
              omega
            have hcomp : Compatible (iv i) (iv k) :=
              pairwise_symm_mem (fun _ _ h => compatible_symm h) hcompat hiS hk hik
            have hfin : (iv i).finish ≤ (iv k).start :=
              compatible_finish_le_start iv n i k hsort hpos hilt (by omega) hcomp
            by_cases hltp : i < prevCompat iv k
            · exact hltp
            · have hgt := prevCompat_complete iv k i (by omega) hilt
              omega
          have hp : prevCompat iv k ≤ k := prevCompat_le iv k
          have hsub : totalWeight iv S' ≤ wisDP iv (prevCompat iv k) :=
            ih (prevCompat iv k) (by omega) (by omega) S' hvalid'
          have hsplit : totalWeight iv S = (iv k).weight + totalWeight iv S' :=
            totalWeight_eq_add_removeAll iv k hnodup hk
          simp only [Nat.max_def]
          split <;> omega
        · have hvalid' : ValidSchedule iv k S := by
            refine ⟨?_, hnodup, hcompat⟩
            intro i hi
            have hilt := hbound i hi
            have hne : i ≠ k := fun h => hk (h ▸ hi)
            omega
          have hsub : totalWeight iv S ≤ wisDP iv k :=
            ih k (Nat.lt_succ_self k) (by omega) S hvalid'
          simp only [Nat.max_def]
          split <;> omega
  exact aux n (Nat.le_refl n)

/-- Combined exactness theorem: `wisWitness iv n` is a valid schedule achieving
    `wisDP iv n`, and no valid schedule achieves a strictly greater weight. -/
theorem wis_exact (iv : Nat → Interval) (n : Nat)
    (hsort : SortedByFinish iv n) (hpos : PositiveDuration iv n) :
    ValidSchedule iv n (wisWitness iv n) ∧
    totalWeight iv (wisWitness iv n) = wisDP iv n ∧
    ∀ S, ValidSchedule iv n S → totalWeight iv S ≤ wisDP iv n :=
  ⟨wisWitness_valid iv n hsort, wisWitness_weight iv n, wisDP_optimal iv n hsort hpos⟩

end Algorithms.WeightedIntervalScheduling

#print axioms Algorithms.WeightedIntervalScheduling.wisWitness_valid
#print axioms Algorithms.WeightedIntervalScheduling.wisWitness_weight
#print axioms Algorithms.WeightedIntervalScheduling.wisDP_optimal
#print axioms Algorithms.WeightedIntervalScheduling.wis_exact
