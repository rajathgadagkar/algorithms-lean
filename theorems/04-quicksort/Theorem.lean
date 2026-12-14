/-!
# Quicksort: Partition Invariant and Total Correctness

Formalization of Hoare-style functional Quicksort on `List Nat` with
well-founded termination on list length.

We prove:
1. **Partition Invariants** (`partition_le`, `partition_gt`, `partition_count`,
   `partition_length`): partitioning `xs` around `p` splits it into elements
   `≤ p` and elements `> p` while preserving all multiplicities and total length.
2. **Sortedness** (`quicksort_sorted`): `quicksort xs` is non-decreasing.
3. **Permutation** (`quicksort_perm`): `quicksort xs` preserves the exact
   multiplicity of every natural number.
4. **Length Preservation** (`quicksort_length`): `(quicksort xs).length = xs.length`.
-/

namespace Algorithms.Quicksort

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

theorem Sorted.of_head_le {x : Nat} {xs : List Nat}
    (hle : ∀ y ∈ xs, x ≤ y) (hxs : Sorted xs) : Sorted (x :: xs) := by
  cases xs with
  | nil => exact .single x
  | cons y ys => exact .cons (hle y (.head _)) hxs

theorem Sorted.append : ∀ {xs ys : List Nat},
    Sorted xs → Sorted ys → (∀ a ∈ xs, ∀ b ∈ ys, a ≤ b) → Sorted (xs ++ ys)
  | [], ys, _, hys, _ => hys
  | x :: xs, ys, hxs, hys, hle => by
    simp only [List.cons_append]
    apply Sorted.of_head_le
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hxs.head_le z h1
      · exact hle x (.head _) z h2
    · have hxs_tail : Sorted xs := by
        cases hxs with
        | single => exact .nil
        | cons _ ht => exact ht
      exact Sorted.append hxs_tail hys (fun a ha b hb => hle a (.tail _ ha) b hb)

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

theorem mem_iff_count_pos (a : Nat) : ∀ (xs : List Nat), a ∈ xs ↔ 0 < count a xs
  | [] => by simp [count]
  | x :: xs => by
    simp only [List.mem_cons, count]
    have ih := mem_iff_count_pos a xs
    by_cases hxa : x = a
    · subst hxa
      simp
      omega
    · have hne : a ≠ x := Ne.symm hxa
      simp [hxa, hne, ih]

/-- Partition `xs` around pivot `p` into `(le, gt)` where every element of `le`
is `≤ p` and every element of `gt` is `> p`. -/
def partition (p : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    let res := partition p xs
    if x ≤ p then (x :: res.1, res.2) else (res.1, x :: res.2)

/-- **Partition length invariant**: the sum of the two partition lengths equals
the input length. -/
theorem partition_length (p : Nat) : ∀ (xs : List Nat),
    (partition p xs).1.length + (partition p xs).2.length = xs.length
  | [] => rfl
  | x :: xs => by
    unfold partition
    dsimp only
    have ih := partition_length p xs
    split <;> simp <;> omega

/-- **Partition left invariant**: all elements in the left partition are `≤ p`. -/
theorem partition_le (p : Nat) : ∀ (xs : List Nat),
    ∀ x ∈ (partition p xs).1, x ≤ p
  | [], x, hx => by cases hx
  | y :: ys, x, hx => by
    unfold partition at hx
    dsimp only at hx
    split at hx
    · rename_i hyp
      cases hx with
      | head => exact hyp
      | tail _ hx' => exact partition_le p ys x hx'
    · exact partition_le p ys x hx

/-- **Partition right invariant**: all elements in the right partition are `> p`. -/
theorem partition_gt (p : Nat) : ∀ (xs : List Nat),
    ∀ x ∈ (partition p xs).2, p < x
  | [], x, hx => by cases hx
  | y :: ys, x, hx => by
    unfold partition at hx
    dsimp only at hx
    split at hx
    · exact partition_gt p ys x hx
    · rename_i hnot
      cases hx with
      | head => omega
      | tail _ hx' => exact partition_gt p ys x hx'

/-- **Partition multiplicity invariant**: element counts are conserved across the
two partitions. -/
theorem partition_count (p a : Nat) : ∀ (xs : List Nat),
    count a (partition p xs).1 + count a (partition p xs).2 = count a xs
  | [] => rfl
  | x :: xs => by
    unfold partition
    dsimp only
    have ih := partition_count p a xs
    split <;> simp only [count] <;> omega

/-- Functional Quicksort on `List Nat`, terminating by well-founded recursion on
list length. -/
def quicksort : List Nat → List Nat
  | [] => []
  | p :: xs =>
    let parts := partition p xs
    quicksort parts.1 ++ [p] ++ quicksort parts.2
termination_by xs => xs.length
decreasing_by
  · have h := partition_length p xs; simp; omega
  · have h := partition_length p xs; simp; omega

/-- **Permutation**: `quicksort xs` preserves the multiplicity of every element. -/
theorem quicksort_perm (xs : List Nat) : Perm xs (quicksort xs) := by
  intro a
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match xs with
    | [] => unfold quicksort; rfl
    | p :: xs' =>
      unfold quicksort
      dsimp only
      have hlen := partition_length p xs'
      have h1 : (partition p xs').1.length < n := by simp at hn; omega
      have h2 : (partition p xs').2.length < n := by simp at hn; omega
      rw [count_append, count_append, ← ih _ h1 _ rfl, ← ih _ h2 _ rfl]
      have hpc := partition_count p a xs'
      simp only [count]
      omega

/-- Membership is preserved by `quicksort`. -/
theorem mem_quicksort {a : Nat} {xs : List Nat} : a ∈ quicksort xs ↔ a ∈ xs := by
  rw [mem_iff_count_pos, mem_iff_count_pos, ← quicksort_perm xs a]

/-- **Length preservation**: `(quicksort xs).length = xs.length`. -/
theorem quicksort_length (xs : List Nat) : (quicksort xs).length = xs.length := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match xs with
    | [] => unfold quicksort; exact hn
    | p :: xs' =>
      unfold quicksort
      dsimp only
      have hlen := partition_length p xs'
      have h1 : (partition p xs').1.length < n := by simp at hn; omega
      have h2 : (partition p xs').2.length < n := by simp at hn; omega
      simp only [List.length_append, ih _ h1 _ rfl, ih _ h2 _ rfl, List.length_cons,
        List.length_nil]
      simp only [List.length_cons] at hn
      omega

/-- **Sortedness**: `quicksort xs` is always sorted. -/
theorem quicksort_sorted (xs : List Nat) : Sorted (quicksort xs) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match xs with
    | [] => unfold quicksort; exact .nil
    | p :: xs' =>
      unfold quicksort
      dsimp only
      have hlen := partition_length p xs'
      have h1 : (partition p xs').1.length < n := by simp at hn; omega
      have h2 : (partition p xs').2.length < n := by simp at hn; omega
      have hs1 := ih _ h1 _ rfl
      have hs2 := ih _ h2 _ rfl
      have hs_right : Sorted ([p] ++ quicksort (partition p xs').2) := by
        apply Sorted.append (.single p) hs2
        intro a ha b hb
        cases ha with
        | head =>
          have hb' : b ∈ (partition p xs').2 := mem_quicksort.mp hb
          have hgt := partition_gt p xs' b hb'
          omega
        | tail _ hnil => cases hnil
      rw [List.append_assoc]
      apply Sorted.append hs1 hs_right
      intro a ha b hb
      have ha' : a ∈ (partition p xs').1 := mem_quicksort.mp ha
      have hap : a ≤ p := partition_le p xs' a ha'
      rcases List.mem_append.mp hb with hb1 | hb2
      · cases hb1 with
        | head => exact hap
        | tail _ hnil => cases hnil
      · have hb' : b ∈ (partition p xs').2 := mem_quicksort.mp hb2
        have hgt := partition_gt p xs' b hb'
        omega

#print axioms partition_le
#print axioms partition_gt
#print axioms partition_count
#print axioms partition_length
#print axioms quicksort_sorted
#print axioms quicksort_perm
#print axioms quicksort_length

end Algorithms.Quicksort
