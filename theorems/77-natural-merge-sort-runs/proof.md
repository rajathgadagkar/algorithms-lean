# Natural Merge Sort & Monotone Run Decomposition

## Historical Context

Standard top-down or bottom-up merge sort always performs $\Theta(n \log n)$ work, even when the input is already sorted or nearly sorted. **Natural Merge Sort** (analyzed in Donald E. Knuth's *The Art of Computer Programming*, Vol. 3, §5.2.4, and later refined into **Timsort** by Tim Peters in 2002 for Python and Java) exploits pre-existing order by first decomposing the input into maximal non-decreasing (monotone) runs and then repeatedly merging adjacent runs pairwise. When an input contains $r$ maximal runs, Natural Merge Sort requires only $\lceil \log_2 r \rceil$ merge passes—in particular, zero merge passes on already-sorted inputs.

## Theorem Statement

Let `Sorted : List Nat → Prop` denote non-decreasing order and `Perm xs ys` denote multiplicity equality (`∀ v, xs.count v = ys.count v`). Define:
- `splitRuns xs : List (List Nat)` decomposing `xs` into maximal non-decreasing runs;
- `mergePass runs` merging adjacent runs pairwise via `merge`;
- `mergeAll runs` iterating `mergePass` until at most one run remains (with pass counter `mergePassCount`);
- `naturalMergeSort xs := mergeAll (splitRuns xs)`.

**Theorem (Natural Merge Sort & Monotone Run Decomposition).**
1. *(Run Decomposition)* For every list `xs`:
   - every run `r ∈ splitRuns xs` is nonempty (`r ≠ []`) and `Sorted r`;
   - `(splitRuns xs).flatten = xs`;
   - adjacent runs are maximal (`RunsMaximal (splitRuns xs)`: the last element of each run is strictly greater than the first element of the next run).
2. *(Total Correctness)* `naturalMergeSort xs` is `Sorted` and satisfies `Perm (naturalMergeSort xs) xs`.
3. *(Adaptive Best-Case)* If `Sorted xs`, then `(splitRuns xs).length ≤ 1` and `mergePassCount (splitRuns xs) = 0` (zero merge passes needed).

## Proof Overview

1. **Maximal Run Decomposition (`splitRuns_nonempty_and_sorted`, `splitRuns_flatten`, `splitRuns_maximal`):** Structural induction on `xs`. At each step `x :: xs`, if `x` is at most the head `y` of the leading run of `splitRuns xs`, `x` extends that run (preserving nonemptiness, sortedness, flatten identity, and boundary descents); otherwise `[x]` begins a new run with strict descent `y < x` across the boundary.
2. **Pairwise Merging & Termination (`merge_sorted`, `merge_count`, `mergePass_length_lt`, `mergeAll_sorted`, `mergeAll_count`):** `merge` preserves sortedness and sums element counts (`(merge xs ys).count v = xs.count v + ys.count v`). For any list of $\ge 2$ runs, `mergePass` strictly decreases the number of runs (`mergePass_length_lt`), proving well-founded termination of `mergeAll` and `mergePassCount`. Well-founded induction on `runs.length` lifts sortedness and multiplicity preservation from `mergePass` to `mergeAll`, establishing `naturalMergeSort_correct`.
3. **Adaptive Best-Case (`splitRuns_of_sorted_cons`, `splitRuns_sorted_adaptive`):** For any sorted nonempty list `x :: xs`, every adjacent pair satisfies `x ≤ y`, so `splitRuns (x :: xs) = [x :: xs]`. Thus `(splitRuns xs).length ≤ 1` for all sorted `xs`, and `mergePassCount (splitRuns xs) = 0`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.NaturalMergeSort`) |
|---|---|
| Non-decreasing list & permutation | `Sorted`, `Perm` |
| Maximal monotone run decomposition | `splitRuns`, `RunsMaximal` |
| Two-way merge & pairwise pass | `merge`, `mergePass`, `mergePass_length_lt` |
| Iterated merge & pass counter | `mergeAll`, `mergePassCount`, `naturalMergeSort` |
| (1) Run nonemptiness, sortedness, flatten, maximality | `splitRuns_nonempty_and_sorted`, `splitRuns_flatten`, `splitRuns_maximal` |
| (2) Natural merge sort total correctness | `merge_sorted`, `merge_count`, `mergeAll_sorted`, `mergeAll_count`, `naturalMergeSort_correct` |
| (3) Adaptive best-case (zero merge passes) | `splitRuns_of_sorted_cons`, `splitRuns_sorted_adaptive` |
