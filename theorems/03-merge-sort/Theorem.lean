/-!
# Merge Sort: Divide-and-Conquer Correctness and Permutation

Formalization of top-down merge sort on `List Nat` with well-founded
termination on list length.

We prove:
1. **Sortedness** (`mergeSort_sorted`): `mergeSort xs` is non-decreasing.
2. **Permutation** (`mergeSort_perm`): `mergeSort xs` preserves the exact
   multiplicity of every natural number.
3. **Length Preservation** (`length_mergeSort`): `(mergeSort xs).length = xs.length`.
-/

namespace Algorithms.MergeSort

/-- A list of natural numbers is sorted when adjacent elements are non-decreasing. -/
inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons {x y : Nat} {ys : List Nat} : x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)

theorem Sorted.head_le {x : Nat} {xs : List Nat} (h : Sorted (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    cases h with
    | cons hxz hzs =>
      intro y hy
      cases hy with
      | head => exact hxz
      | tail _ hy' => exact Nat.le_trans hxz (ih hzs y hy')

theorem Sorted.tail {x : Nat} {xs : List Nat} (h : Sorted (x :: xs)) : Sorted xs := by
  cases h with
  | single => exact .nil
  | cons _ hxs => exact hxs

theorem Sorted.of_head_le {x : Nat} {xs : List Nat}
    (hle : ∀ y ∈ xs, x ≤ y) (hxs : Sorted xs) : Sorted (x :: xs) := by
  cases xs with
  | nil => exact .single x
  | cons y ys => exact .cons (hle y (.head _)) hxs

/-- Multiplicity of `a` in a list of natural numbers. -/
def count (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + count a xs

/-- Two lists are permutations of each other when every element has the same
multiplicity in both lists. -/
def Perm (xs ys : List Nat) : Prop :=
  ∀ a : Nat, count a xs = count a ys

theorem count_append (a : Nat) : ∀ (xs ys : List Nat),
    count a (xs ++ ys) = count a xs + count a ys
  | [], ys => by simp [count]
  | x :: xs, ys => by
    simp only [List.cons_append, count, count_append a xs ys]
    omega

/-- Merge two sorted lists into a single sorted list. -/
def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: merge xs (y :: ys)
    else y :: merge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem mem_merge {z : Nat} : ∀ {xs ys : List Nat},
    z ∈ merge xs ys → z ∈ xs ∨ z ∈ ys
  | [], ys, h => by unfold merge at h; exact Or.inr h
  | x :: xs, [], h => by unfold merge at h; exact Or.inl h
  | x :: xs, y :: ys, h => by
    unfold merge at h
    split at h
    · cases h with
      | head => exact Or.inl (.head _)
      | tail _ h' =>
        rcases mem_merge h' with h1 | h2
        · exact Or.inl (.tail _ h1)
        · exact Or.inr h2
    · cases h with
      | head => exact Or.inr (.head _)
      | tail _ h' =>
        rcases mem_merge h' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (.tail _ h2)
termination_by xs ys => xs.length + ys.length

theorem merge_sorted : ∀ {xs ys : List Nat},
    Sorted xs → Sorted ys → Sorted (merge xs ys)
  | [], ys, _, hys => by unfold merge; exact hys
  | x :: xs, [], hxs, _ => by unfold merge; exact hxs
  | x :: xs, y :: ys, hxs, hys => by
    unfold merge
    split
    · rename_i hxy
      apply Sorted.of_head_le
      · intro z hz
        rcases mem_merge hz with h1 | h2
        · exact hxs.head_le z h1
        · cases h2 with
          | head => exact hxy
          | tail _ h2' => exact Nat.le_trans hxy (hys.head_le z h2')
      · exact merge_sorted hxs.tail hys
    · rename_i hnot
      have hyx : y ≤ x := by omega
      apply Sorted.of_head_le
      · intro z hz
        rcases mem_merge hz with h1 | h2
        · cases h1 with
          | head => exact hyx
          | tail _ h1' => exact Nat.le_trans hyx (hxs.head_le z h1')
        · exact hys.head_le z h2
      · exact merge_sorted hxs hys.tail
termination_by xs ys => xs.length + ys.length

theorem count_merge (a : Nat) : ∀ (xs ys : List Nat),
    count a (merge xs ys) = count a xs + count a ys
  | [], ys => by simp [merge, count]
  | x :: xs, [] => by simp [merge, count]
  | x :: xs, y :: ys => by
    unfold merge
    split
    · simp only [count, count_merge a xs (y :: ys)]
      omega
    · simp only [count, count_merge a (x :: xs) ys]
      omega
termination_by xs ys => xs.length + ys.length

theorem length_merge : ∀ (xs ys : List Nat),
    (merge xs ys).length = xs.length + ys.length
  | [], ys => by simp [merge]
  | x :: xs, [] => by simp [merge]
  | x :: xs, y :: ys => by
    unfold merge
    split
    · simp only [List.length_cons, length_merge xs (y :: ys)]
      omega
    · simp only [List.length_cons, length_merge (x :: xs) ys]
      omega
termination_by xs ys => xs.length + ys.length

/-- Top-down merge sort on `List Nat`. Splits the list at `xs.length / 2`,
recursively sorts both halves, and merges the results. -/
def mergeSort (xs : List Nat) : List Nat :=
  if h : xs.length < 2 then
    xs
  else
    let mid := xs.length / 2
    merge (mergeSort (xs.take mid)) (mergeSort (xs.drop mid))
termination_by xs.length
decreasing_by
  · simp; omega
  · simp; omega

/-- **Sortedness**: `mergeSort xs` is always sorted. -/
theorem mergeSort_sorted (xs : List Nat) : Sorted (mergeSort xs) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold mergeSort
    split
    · rename_i hlt
      match xs with
      | [] => exact .nil
      | [x] => exact .single x
      | _ :: _ :: _ => simp at hlt; omega
    · rename_i hge
      dsimp only
      have h1 : (xs.take (xs.length / 2)).length < n := by simp; omega
      have h2 : (xs.drop (xs.length / 2)).length < n := by simp; omega
      exact merge_sorted
        (ih _ h1 _ rfl)
        (ih _ h2 _ rfl)

/-- **Permutation**: `mergeSort xs` preserves every element's multiplicity. -/
theorem mergeSort_perm (xs : List Nat) : Perm xs (mergeSort xs) := by
  intro a
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold mergeSort
    split
    · rfl
    · rename_i hge
      dsimp only
      have h1 : (xs.take (xs.length / 2)).length < n := by simp; omega
      have h2 : (xs.drop (xs.length / 2)).length < n := by simp; omega
      rw [count_merge, ← ih _ h1 _ rfl, ← ih _ h2 _ rfl, ← count_append,
        List.take_append_drop]

/-- **Length preservation**: `(mergeSort xs).length = xs.length`. -/
theorem length_mergeSort (xs : List Nat) : (mergeSort xs).length = xs.length := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold mergeSort
    split
    · exact hn
    · rename_i hge
      dsimp only
      have h1 : (xs.take (xs.length / 2)).length < n := by simp; omega
      have h2 : (xs.drop (xs.length / 2)).length < n := by simp; omega
      rw [length_merge, ih _ h1 _ rfl, ih _ h2 _ rfl]
      simp; omega

#print axioms mergeSort_sorted
#print axioms mergeSort_perm
#print axioms length_mergeSort

end Algorithms.MergeSort
