# Binary Search for the $k$-th Element & Median of Two Sorted Arrays

## Historical Context

Finding the $k$-th smallest element (or median) of the union of two sorted arrays of sizes $m$ and $n$ in logarithmic time is a classic divide-and-conquer problem popularized by Michael I. Shamos (1975) and featured in Cormen, Leiserson, Rivest, and Stein (*Introduction to Algorithms*, CLRS). Rather than merging the two arrays in $\Theta(m + n)$ time, the halving algorithm eliminates $\lfloor (k+1)/2 \rfloor$ candidates on each comparison, achieving $O(\log k)$ time—and hence $O(\log(m+n))$ for the median.

## Theorem Statement

Let `Sorted : List Nat → Prop` denote non-decreasing order and `merge : List Nat → List Nat → List Nat` denote standard two-way sorted merge. Define the halving selection algorithm `kthTwoSorted k A B : Option Nat`:
- If `A = []`, return `B[k]?`; if `B = []`, return `A[k]?`; if `k = 0` with `A = a :: _`, `B = b :: _`, return `some (min a b)`.
- Otherwise, let `step := (k + 1) / 2`, `i := min step A.length`, and `j := min step B.length`. If `A[i - 1] ≤ B[j - 1]`, recurse on `kthTwoSorted (k - i) (A.drop i) B`; otherwise recurse on `kthTwoSorted (k - j) A (B.drop j)`.

Define the step counter `kthSteps k A B : Nat` mirroring `kthTwoSorted`, the lower median `medianTwoSorted A B := kthTwoSorted ((A.length + B.length - 1) / 2) A B`, and integer logarithm `log2 n`.

**Theorem (Selection Correctness & Logarithmic Step Bound).**
1. *(Exact $k$-th Element Correctness)* For all sorted `A, B : List Nat` and `k < A.length + B.length` (in fact for all `k`),
   `kthTwoSorted k A B = (merge A B)[k]?`.
2. *(Median Corollary)* For all sorted `A, B : List Nat` with `0 < A.length + B.length`,
   `medianTwoSorted A B = (merge A B)[(A.length + B.length - 1) / 2]?`.
3. *(Logarithmic Step Bound)* For all `k : Nat` and `A, B : List Nat`,
   `kthSteps k A B ≤ 2 * log2 (k + 1) + 2`.

## Proof Overview

1. **Uniqueness of Sorted Permutations (`sorted_perm_eq`, `merge_sorted`, `merge_comm`):** Any two sorted lists with equal element counts are identical. Since `merge` preserves sortedness and sums element counts, `merge` is commutative on sorted inputs and uniquely determined by its multiset of elements.
2. **Prefix-Elimination Lemma (`merge_drop_left_getElem?`):** When `1 ≤ i ≤ A.length`, `1 ≤ j ≤ B.length`, `i + j ≤ k + 1`, and `x = A[i - 1] ≤ B[j - 1]`, split `M := merge (A.drop i) B` around `x` into `M_lt` (`< x`) and `M_ge` (`≥ x`). By sortedness, `merge A B = (merge (A.take i) M_lt) ++ M_ge` and `M = M_lt ++ M_ge`. Every element of `A.drop i` and `B.drop (j - 1)` is `≥ x`, so `M_lt.length ≤ j - 1`, giving `i + M_lt.length ≤ k`. Hence both `(merge A B)[k]?` and `M[k - i]?` index into `M_ge` at the exact same offset `k - (i + M_lt.length)`. Well-founded induction on `k + A.length + B.length` (using `merge_comm` for the symmetric branch) establishes `kthTwoSorted_correct` and `medianTwoSorted_correct`.
3. **Logarithmic Step Bound (`kthSteps_one_step`, `kthSteps_le_log2`):** From any `k ≥ 1`, one step either empties one list (terminating in `≤ 2` total steps) or reduces `k` to `k₁ = k - (k + 1) / 2`. Two consecutive non-terminating steps reduce `k` to `k₂ = k₁ - (k₁ + 1) / 2`, which satisfies `k₂ + 1 ≤ (k + 1) / 2` for all `k ≥ 2`, dropping `log2 (k + 1)` by at least `1`. Strong induction on `k` yields `kthSteps k A B ≤ 2 * log2 (k + 1) + 2`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.KthTwoSortedArrays`) |
|---|---|
| Non-decreasing list & permutation | `Sorted`, `Perm`, `sorted_perm_eq` |
| Two-way merge & commutativity | `merge`, `merge_sorted`, `merge_count`, `merge_comm` |
| Prefix-elimination identity | `merge_drop_left_getElem?` |
| Halving $k$-th selection & median | `kthTwoSorted`, `medianTwoSorted` |
| Step counter & binary logarithm | `kthSteps`, `log2` |
| (1) Exact $k$-th element correctness | `kthTwoSorted_correct_all`, `kthTwoSorted_correct` |
| (2) Median correctness corollary | `medianTwoSorted_correct` |
| (3) Logarithmic step bound | `kthSteps_one_step`, `kthSteps_le_log2` |
