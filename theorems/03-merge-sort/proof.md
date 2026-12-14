# Merge Sort: Divide-and-Conquer Correctness and Permutation

## Historical Context

Merge sort was invented by John von Neumann in 1945 while designing the EDVAC stored-program computer—making it one of the earliest divide-and-conquer algorithms in computer science. Unlike quadratic sorting algorithms, merge sort achieves optimal worst-case comparison complexity $O(n \log n)$ by recursively halving the input and combining sorted sublists in linear time via a two-pointer merge.

## Theorem Statement

Let `merge : List Nat → List Nat → List Nat` combine two lists by repeatedly taking the smaller head, and define top-down `mergeSort : List Nat → List Nat` by:
- If `xs.length < 2`, return `xs`.
- Otherwise, let `mid = xs.length / 2` and return `merge (mergeSort (xs.take mid)) (mergeSort (xs.drop mid))`.

Then for every list `xs : List Nat`:
1. **Sortedness**: `Sorted (mergeSort xs)` — adjacent elements in `mergeSort xs` are non-decreasing.
2. **Permutation**: `Perm xs (mergeSort xs)` — for every $a \in \mathbb{N}$, `count a xs = count a (mergeSort xs)`.
3. **Length Preservation**: `(mergeSort xs).length = xs.length`.

## Proof Overview

- **Termination**: `merge` terminates by well-founded recursion on `xs.length + ys.length`. `mergeSort` terminates by well-founded recursion on `xs.length`, because when `xs.length ≥ 2`, both `xs.take (xs.length / 2)` and `xs.drop (xs.length / 2)` have strictly smaller length than `xs`.
- **Merge Invariants**: By well-founded induction on `xs.length + ys.length`:
  - `mem_merge`: every element of `merge xs ys` belongs to either `xs` or `ys`.
  - `merge_sorted`: if `Sorted xs` and `Sorted ys`, then `Sorted (merge xs ys)`. When `x ≤ y`, `x` is bounded above by all elements of `xs` (by `Sorted.head_le`) and all elements of `y :: ys` (by transitivity through `y`), so `x` is `≤` every element of `merge xs (y :: ys)`. The symmetric case `y < x` follows identically.
  - `count_merge`: `count a (merge xs ys) = count a xs + count a ys`.
  - `length_merge`: `(merge xs ys).length = xs.length + ys.length`.
- **Merge Sort Correctness**: By strong induction on `xs.length`:
  - Base case (`xs.length < 2`): `[]` and `[x]` are trivially sorted, and `mergeSort xs = xs`.
  - Inductive step (`xs.length ≥ 2`): `mergeSort_sorted` applies `merge_sorted` to the two recursively sorted halves. `mergeSort_perm` uses `count_merge`, the inductive hypotheses, `count_append`, and `List.take_append_drop` (`xs.take mid ++ xs.drop mid = xs`). `length_mergeSort` follows from `length_merge` and the inductive hypotheses.

## Lean 4 Formalization Mapping

| Mathematical Concept / Result | Lean 4 Declaration (`Algorithms.MergeSort`) |
|---|---|
| Sortedness predicate on `List Nat` | `Sorted`, `Sorted.head_le`, `Sorted.tail`, `Sorted.of_head_le` |
| Element multiplicity & permutation | `count`, `Perm`, `count_append` |
| Linear two-way merge | `merge`, `mem_merge`, `merge_sorted`, `count_merge`, `length_merge` |
| Top-down merge sort | `mergeSort` |
| Sortedness of output | `mergeSort_sorted` |
| Permutation property | `mergeSort_perm` |
| Length preservation | `length_mergeSort` |
