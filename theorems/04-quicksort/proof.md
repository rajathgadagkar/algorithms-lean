# Quicksort: Partition Invariant and Total Correctness

## Historical Context

Quicksort was invented by C. A. R. Hoare in 1959 while working on machine translation of Russian at Moscow State University and published in *Communications of the ACM* in 1961. By partitioning an input around a chosen pivot into elements $\le p$ and elements $> p$ and sorting the two subproblems recursively, Quicksort achieves $O(n \log n)$ expected time and remains one of the fastest practical comparison-sorting algorithms. Formally verifying Quicksort requires establishing both non-structural well-founded termination (since partition sizes depend on data values) and the full partition invariants linking membership, ordering, and multiplicities.

## Theorem Statement

Define `partition (p : Nat) : List Nat → List Nat × List Nat` by splitting `xs` into `(le, gt)` where `x ≤ p` goes to `le` and `x > p` goes to `gt`, and define `quicksort : List Nat → List Nat` by:
- `quicksort [] = []`
- `quicksort (p :: xs) = quicksort (partition p xs).1 ++ [p] ++ quicksort (partition p xs).2`

Then:
1. **Partition Invariants**: For all `p : Nat` and `xs : List Nat`:
   - `partition_le`: `∀ x ∈ (partition p xs).1, x ≤ p`
   - `partition_gt`: `∀ x ∈ (partition p xs).2, p < x`
   - `partition_count`: `∀ a, count a (partition p xs).1 + count a (partition p xs).2 = count a xs`
   - `partition_length`: `(partition p xs).1.length + (partition p xs).2.length = xs.length`
2. **Sortedness**: `Sorted (quicksort xs)`.
3. **Permutation**: `Perm xs (quicksort xs)` (i.e., `∀ a, count a xs = count a (quicksort xs)`).
4. **Length Preservation**: `(quicksort xs).length = xs.length`.

## Proof Overview

- **Partition Invariants**: All four invariants (`partition_length`, `partition_le`, `partition_gt`, `partition_count`) are proved by structural induction on `xs`.
- **Termination**: `quicksort` terminates by well-founded recursion on `xs.length`: by `partition_length`, both `(partition p xs).1.length ≤ xs.length < (p :: xs).length` and `(partition p xs).2.length ≤ xs.length < (p :: xs).length`.
- **Permutation & Membership**: `quicksort_perm` is proved by strong induction on `xs.length`, combining `count_append` with `partition_count`. Because `a ∈ xs ↔ 0 < count a xs` (`mem_iff_count_pos`), `quicksort_perm` immediately yields `mem_quicksort : a ∈ quicksort xs ↔ a ∈ xs`.
- **Sortedness**: We prove a general concatenation lemma `Sorted.append`: if `Sorted xs`, `Sorted ys`, and `∀ a ∈ xs, ∀ b ∈ ys, a ≤ b`, then `Sorted (xs ++ ys)`. By strong induction on `xs.length`, for `p :: xs'`, the recursive calls produce sorted lists `L = quicksort (partition p xs').1` and `R = quicksort (partition p xs').2`. Using `mem_quicksort`, every element of `L` is `≤ p` (by `partition_le`) and every element of `R` is `> p` (by `partition_gt`), so two applications of `Sorted.append` establish `Sorted (L ++ [p] ++ R)`.

## Lean 4 Formalization Mapping

| Mathematical Concept / Result | Lean 4 Declaration (`Algorithms.Quicksort`) |
|---|---|
| Sortedness & append lemma | `Sorted`, `Sorted.head_le`, `Sorted.of_head_le`, `Sorted.append` |
| Multiplicity, permutation, membership | `count`, `Perm`, `count_append`, `mem_iff_count_pos` |
| Pivot partition & invariants | `partition`, `partition_length`, `partition_le`, `partition_gt`, `partition_count` |
| Functional Quicksort | `quicksort` |
| Permutation property | `quicksort_perm`, `mem_quicksort` |
| Length preservation | `quicksort_length` |
| Sortedness of output | `quicksort_sorted` |
