/-
  Theorem 77: Natural Merge Sort & Monotone Run Decomposition
  Knuth TAOCP Vol. 3 §5.2.4, Tim Peters (2002, Timsort)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.NaturalMergeSort

/-! ## Core Definitions -/

/-- A list is sorted (non-decreasing). -/
def Sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ Sorted (y :: xs)

/-- Two lists are permutations if they have the same multiplicity for every element. -/
def Perm (xs ys : List Nat) : Prop :=
  ∀ v, xs.count v = ys.count v

/-- Decompose a list into maximal non-decreasing (monotone) runs. -/
def splitRuns : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    match splitRuns xs with
    | [] => [[x]]
    | [] :: rs => [x] :: rs
    | (y :: ys) :: rs =>
      if x ≤ y then (x :: y :: ys) :: rs
      else [x] :: (y :: ys) :: rs

/-- Merge two sorted lists into a single sorted list. -/
def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: merge xs (y :: ys)
    else y :: merge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- One pairwise merge pass over a list of runs. -/
def mergePass : List (List Nat) → List (List Nat)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rs => merge r1 r2 :: mergePass rs

private theorem mergePass_length_le (runs : List (List Nat)) :
    (mergePass runs).length ≤ runs.length := by
  match runs with
  | [] => simp [mergePass]
  | [_] => simp [mergePass]
  | r1 :: r2 :: rs =>
    simp only [mergePass, List.length_cons]
    have := mergePass_length_le rs
    omega

theorem mergePass_length_lt (r1 r2 : List Nat) (rs : List (List Nat)) :
    (mergePass (r1 :: r2 :: rs)).length < (r1 :: r2 :: rs).length := by
  simp only [mergePass, List.length_cons]
  have := mergePass_length_le rs
  omega

/-- Repeatedly apply pairwise `mergePass` until at most one run remains. -/
def mergeAll (runs : List (List Nat)) : List Nat :=
  match runs with
  | [] => []
  | [r] => r
  | r1 :: r2 :: rs =>
    have : (mergePass (r1 :: r2 :: rs)).length < (r1 :: r2 :: rs).length :=
      mergePass_length_lt r1 r2 rs
    mergeAll (mergePass (r1 :: r2 :: rs))
termination_by runs.length

/-- Count the number of merge passes performed by `mergeAll`. -/
def mergePassCount (runs : List (List Nat)) : Nat :=
  match runs with
  | [] => 0
  | [_] => 0
  | r1 :: r2 :: rs =>
    have : (mergePass (r1 :: r2 :: rs)).length < (r1 :: r2 :: rs).length :=
      mergePass_length_lt r1 r2 rs
    1 + mergePassCount (mergePass (r1 :: r2 :: rs))
termination_by runs.length

/-- Natural Merge Sort: decompose into monotone runs, then repeatedly merge pairwise. -/
def naturalMergeSort (xs : List Nat) : List Nat :=
  mergeAll (splitRuns xs)

/-! ## Result (1): Run Decomposition Properties -/

/-- Every run produced by `splitRuns` is nonempty and sorted. -/
theorem splitRuns_nonempty_and_sorted (xs : List Nat) :
    ∀ r, r ∈ splitRuns xs → r ≠ [] ∧ Sorted r := by
  induction xs with
  | nil =>
    intro r hr
    simp [splitRuns] at hr
  | cons x xs ih =>
    intro r hr
    simp only [splitRuns] at hr
    cases h : splitRuns xs with
    | nil =>
      rw [h] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨by simp, trivial⟩
    | cons r0 rs =>
      rw [h] at hr
      cases r0 with
      | nil =>
        have hne := (ih [] (by rw [h]; simp)).1
        exact absurd rfl hne
      | cons y ys =>
        have hr0 : Sorted (y :: ys) := (ih (y :: ys) (by rw [h]; simp)).2
        dsimp only at hr
        split at hr
        · rename_i hxy
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact ⟨by simp, ⟨hxy, hr0⟩⟩
          · exact ih r (by rw [h]; simp [hmem])
        · simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hmem
          · exact ⟨by simp, trivial⟩
          · exact ⟨by simp, hr0⟩
          · exact ih r (by rw [h]; simp [hmem])

/-- Flattening `splitRuns xs` recovers `xs` identically. -/
theorem splitRuns_flatten (xs : List Nat) : (splitRuns xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitRuns]
    cases h : splitRuns xs with
    | nil =>
      rw [h] at ih
      simp only [List.flatten_nil] at ih
      simp [ih]
    | cons r0 rs =>
      rw [h] at ih
      cases r0 with
      | nil =>
        simp only [List.flatten_cons, List.nil_append] at ih
        simp [ih]
      | cons y ys =>
        simp only [List.flatten_cons] at ih
        dsimp only
        split
        · simp only [List.flatten_cons, List.cons_append, ih]
        · simp only [List.flatten_cons, List.cons_append, List.nil_append, ih]

/-- Adjacent runs have a strict descent across every boundary (maximality of runs). -/
def RunsMaximal : List (List Nat) → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rs =>
    (∃ a b, r1.getLast? = some a ∧ r2.head? = some b ∧ b < a) ∧ RunsMaximal (r2 :: rs)

/-- Every adjacent pair of runs in `splitRuns xs` has a strict descent at the boundary
    (maximality of runs). -/
theorem splitRuns_maximal (xs : List Nat) : RunsMaximal (splitRuns xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have hsplit_eq : splitRuns (x :: xs) =
        match splitRuns xs with
        | [] => [[x]]
        | [] :: rs => [x] :: rs
        | (y :: ys) :: rs =>
          if x ≤ y then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs := rfl
    rw [hsplit_eq]
    cases h : splitRuns xs with
    | nil => trivial
    | cons r0 rs =>
      cases r0 with
      | nil =>
        have hne := (splitRuns_nonempty_and_sorted xs [] (by rw [h]; simp)).1
        exact absurd rfl hne
      | cons y ys =>
        rw [h] at ih
        dsimp only
        split
        · cases rs with
          | nil => trivial
          | cons r2 rs' =>
            simp only [RunsMaximal] at ih ⊢
            obtain ⟨⟨a, b, hlast, hhead, hlt⟩, hrest⟩ := ih
            refine ⟨⟨a, b, ?_, hhead, hlt⟩, hrest⟩
            simp [List.getLast?_cons, hlast]
        · rename_i hxy
          exact ⟨⟨x, y, rfl, rfl, by omega⟩, ih⟩

/-! ## Result (2): Natural Merge Sort Correctness -/

private theorem merge_head_ge {a : Nat} {xs ys : List Nat}
    (hx : ∀ h : 0 < xs.length, a ≤ xs[0]'h)
    (hy : ∀ h : 0 < ys.length, a ≤ ys[0]'h) :
    ∀ h : 0 < (merge xs ys).length, a ≤ (merge xs ys)[0]'h := by
  match xs, ys with
  | [], ys => simp only [merge]; exact hy
  | x :: xs, [] => simp only [merge]; exact hx
  | x :: xs, y :: ys =>
    intro h
    simp only [merge]
    split
    · exact hx (by simp)
    · exact hy (by simp)

private theorem sorted_cons_iff {x : Nat} {xs : List Nat} :
    Sorted (x :: xs) ↔ (∀ h : 0 < xs.length, x ≤ xs[0]'h) ∧ Sorted xs := by
  cases xs with
  | nil =>
    simp [Sorted]
  | cons y ys =>
    simp [Sorted]

/-- Merging two sorted lists yields a sorted list. -/
theorem merge_sorted {xs ys : List Nat} (hxs : Sorted xs) (hys : Sorted ys) :
    Sorted (merge xs ys) := by
  match xs, ys with
  | [], ys => simp only [merge]; exact hys
  | x :: xs, [] => simp only [merge]; exact hxs
  | x :: xs, y :: ys =>
    simp only [merge]
    rw [sorted_cons_iff] at hxs hys
    split
    · rename_i hxy
      rw [sorted_cons_iff]
      refine ⟨?_, merge_sorted hxs.2 (sorted_cons_iff.mpr hys)⟩
      exact merge_head_ge hxs.1 (fun _ => hxy)
    · rename_i hxy
      have hyx : y ≤ x := by omega
      rw [sorted_cons_iff]
      refine ⟨?_, merge_sorted (sorted_cons_iff.mpr hxs) hys.2⟩
      exact merge_head_ge (fun _ => hyx) hys.1
termination_by xs.length + ys.length

/-- Merging preserves element multiplicities. -/
theorem merge_count (xs ys : List Nat) (v : Nat) :
    (merge xs ys).count v = xs.count v + ys.count v := by
  match xs, ys with
  | [], ys => simp [merge]
  | x :: xs, [] => simp [merge]
  | x :: xs, y :: ys =>
    simp only [merge]
    split
    · simp only [List.count_cons, merge_count xs (y :: ys) v]
      omega
    · simp only [List.count_cons, merge_count (x :: xs) ys v]
      omega
termination_by xs.length + ys.length

/-- `mergePass` preserves sortedness of all runs. -/
theorem mergePass_sorted {runs : List (List Nat)} (h : ∀ r, r ∈ runs → Sorted r) :
    ∀ r, r ∈ mergePass runs → Sorted r := by
  match runs with
  | [] =>
    intro r hr; simp [mergePass] at hr
  | [r0] =>
    intro r hr
    simp only [mergePass, List.mem_singleton] at hr
    subst hr
    exact h r (by simp)
  | r1 :: r2 :: rs =>
    intro r hr
    simp only [mergePass, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact merge_sorted (h r1 (by simp)) (h r2 (by simp))
    · exact mergePass_sorted (fun r' hr' => h r' (by simp [hr'])) r hmem

/-- `mergePass` preserves the multiset of all elements across runs. -/
theorem mergePass_flatten_count (runs : List (List Nat)) (v : Nat) :
    (mergePass runs).flatten.count v = runs.flatten.count v := by
  match runs with
  | [] => rfl
  | [r] => rfl
  | r1 :: r2 :: rs =>
    simp only [mergePass, List.flatten_cons, List.count_append,
               merge_count, mergePass_flatten_count rs v]
    omega

/-- `mergeAll` produces a sorted list if every input run is sorted. -/
theorem mergeAll_sorted (runs : List (List Nat)) (h : ∀ r, r ∈ runs → Sorted r) :
    Sorted (mergeAll runs) := by
  match runs with
  | [] => simp [mergeAll, Sorted]
  | [r] => simp only [mergeAll]; exact h r (by simp)
  | r1 :: r2 :: rs =>
    have hlt : (mergePass (r1 :: r2 :: rs)).length < (r1 :: r2 :: rs).length :=
      mergePass_length_lt r1 r2 rs
    simp only [mergeAll]
    exact mergeAll_sorted (mergePass (r1 :: r2 :: rs)) (mergePass_sorted h)
termination_by runs.length

/-- `mergeAll` preserves the multiset of all elements across runs. -/
theorem mergeAll_count (runs : List (List Nat)) (v : Nat) :
    (mergeAll runs).count v = runs.flatten.count v := by
  match runs with
  | [] => simp [mergeAll]
  | [r] => simp [mergeAll]
  | r1 :: r2 :: rs =>
    have hlt : (mergePass (r1 :: r2 :: rs)).length < (r1 :: r2 :: rs).length :=
      mergePass_length_lt r1 r2 rs
    simp only [mergeAll]
    rw [mergeAll_count (mergePass (r1 :: r2 :: rs)) v, mergePass_flatten_count]
termination_by runs.length

/-- **Natural Merge Sort Total Correctness**: `naturalMergeSort xs` is sorted
    and a permutation of `xs`. -/
theorem naturalMergeSort_correct (xs : List Nat) :
    Sorted (naturalMergeSort xs) ∧ Perm (naturalMergeSort xs) xs := by
  refine ⟨?_, ?_⟩
  · exact mergeAll_sorted (splitRuns xs) (fun r hr => (splitRuns_nonempty_and_sorted xs r hr).2)
  · intro v
    unfold naturalMergeSort
    rw [mergeAll_count, splitRuns_flatten]

/-! ## Result (3): Adaptive Best-Case for Already-Sorted Inputs -/

/-- If a nonempty list `x :: xs` is sorted, `splitRuns` produces the single run `[x :: xs]`. -/
theorem splitRuns_of_sorted_cons {x : Nat} {xs : List Nat} (hs : Sorted (x :: xs)) :
    splitRuns (x :: xs) = [x :: xs] := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [Sorted] at hs
    have hstep : splitRuns (x :: y :: ys) =
        match splitRuns (y :: ys) with
        | [] => [[x]]
        | [] :: rs => [x] :: rs
        | (z :: zs) :: rs => if x ≤ z then (x :: z :: zs) :: rs else [x] :: (z :: zs) :: rs := rfl
    rw [hstep, ih hs.2]
    simp [hs.1]

/-- **Adaptive Best-Case**: if `xs` is already sorted, `splitRuns xs` produces at most 1 run,
    so `mergeAll` performs zero merge passes (`mergePassCount = 0`). -/
theorem splitRuns_sorted_adaptive {xs : List Nat} (hs : Sorted xs) :
    (splitRuns xs).length ≤ 1 ∧ mergePassCount (splitRuns xs) = 0 := by
  cases xs with
  | nil => simp [splitRuns, mergePassCount]
  | cons x xs =>
    rw [splitRuns_of_sorted_cons hs]
    simp [mergePassCount]

end Algorithms.NaturalMergeSort

#print axioms Algorithms.NaturalMergeSort.splitRuns_nonempty_and_sorted
#print axioms Algorithms.NaturalMergeSort.splitRuns_flatten
#print axioms Algorithms.NaturalMergeSort.splitRuns_maximal
#print axioms Algorithms.NaturalMergeSort.naturalMergeSort_correct
#print axioms Algorithms.NaturalMergeSort.splitRuns_sorted_adaptive
