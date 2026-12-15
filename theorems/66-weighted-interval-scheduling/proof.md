# Weighted Interval Scheduling: DP Optimal Substructure & Exactness

## Historical Context

Weighted interval scheduling is a canonical problem in combinatorial optimization and dynamic programming (Kleinberg and Tardos, *Algorithm Design*, Chapter 6). While the unweighted version (maximizing the number of mutually compatible intervals) is solved optimally by the earliest-finish-time greedy algorithm, arbitrary positive weights defeat all simple greedy rules (earliest start, earliest finish, shortest duration, or largest weight). Sorting the $n$ intervals by non-decreasing finish time and computing the rightmost compatible predecessor $p(j)$ for each interval $j$ exposes a clean optimal-substructure recurrence solved in $O(n \log n)$ time via dynamic programming.

## Theorem Statement

Let `iv : Nat → Interval` be a sequence of weighted intervals `(start, finish, weight)` over indices `{0, ..., n - 1}` satisfying:
- `SortedByFinish iv n`: `∀ i j, i ≤ j → j < n → (iv i).finish ≤ (iv j).finish`,
- `PositiveDuration iv n`: `∀ i, i < n → (iv i).start < (iv i).finish`.

Two intervals `a` and `b` are *compatible* (`Compatible a b`) if `a.finish ≤ b.start ∨ b.finish ≤ a.start`. A list of indices `S : List Nat` is a *valid schedule* (`ValidSchedule iv n S`) if every `i ∈ S` satisfies `i < n`, `S` has no duplicates (`Nodup S`), and any two distinct elements of `S` correspond to compatible intervals.

Define the compatible-predecessor count `prevCompat iv j` as the largest `m ≤ j` such that every `i < m` satisfies `(iv i).finish ≤ (iv j).start`. Define the dynamic programming value `wisDP iv : Nat → Nat` and constructive witness `wisWitness iv : Nat → List Nat`:
- $\mathrm{wisDP}(0) = 0$, $\mathrm{wisWitness}(0) = []$,
- $\mathrm{wisDP}(k + 1) = \max\bigl(\mathrm{wisDP}(k),\; w_k + \mathrm{wisDP}(\mathrm{prevCompat}(k))\bigr)$,
- $\mathrm{wisWitness}(k + 1) = k :: \mathrm{wisWitness}(\mathrm{prevCompat}(k))$ if $\mathrm{wisDP}(k) < w_k + \mathrm{wisDP}(\mathrm{prevCompat}(k))$, and $\mathrm{wisWitness}(k)$ otherwise.

**Theorem (Exactness & Global Optimality of Weighted Interval Scheduling DP).** Under `SortedByFinish iv n` and `PositiveDuration iv n`:
1. **Witness Validity (`wisWitness_valid`):** `ValidSchedule iv n (wisWitness iv n)`.
2. **Witness Weight Agreement (`wisWitness_weight`):** `totalWeight iv (wisWitness iv n) = wisDP iv n`.
3. **Global Optimality (`wisDP_optimal`):** For every valid schedule `S` (`ValidSchedule iv n S`), `totalWeight iv S ≤ wisDP iv n`.
4. **Combined Exactness (`wis_exact`):** `wisWitness iv n` is a valid schedule attaining `wisDP iv n`, which is the global maximum over all valid schedules.

## Proof Overview

- **Predecessor Specification (`prevCompat_le`, `prevCompat_compat`, `prevCompat_complete`):** By induction on the scan prefix, `prevCompat iv j ≤ j`, every `i < prevCompat iv j` satisfies `(iv i).finish ≤ (iv j).start` (using `SortedByFinish`), and every `i` with `prevCompat iv j ≤ i < j` satisfies `(iv j).start < (iv i).finish`.
- **Witness Soundness (`wisWitness_valid`, `wisWitness_weight`):** By strong induction on `m ≤ n`. Whenever interval `k` is selected, all indices in the recursive witness `wisWitness iv (prevCompat iv k)` are strictly less than `prevCompat iv k ≤ k`, guaranteeing duplicate-freedom and pairwise compatibility via `prevCompat_compat`. Total weight matches `wisDP` identically by unfolding the `max` choice.
- **Global Optimality (`wisDP_optimal`):** By strong induction on `m ≤ n`. For `m = k + 1` and any valid schedule `S`:
  - If `k ∉ S`, then `S` is a valid schedule on `{0, ..., k - 1}`, so by IH `totalWeight iv S ≤ wisDP iv k ≤ wisDP iv (k + 1)`.
  - If `k ∈ S`, let `S' = removeAll k S`. Since `Nodup S`, `totalWeight iv S = (iv k).weight + totalWeight iv S'`. Every `i ∈ S'` satisfies `i < k` and `Compatible (iv i) (iv k)`; combining `SortedByFinish` and `PositiveDuration` yields `(iv i).finish ≤ (iv k).start`, whence `i < prevCompat iv k` by `prevCompat_complete`. Applying the IH to `S'` at `prevCompat iv k ≤ k` gives `totalWeight iv S ≤ (iv k).weight + wisDP iv (prevCompat iv k) ≤ wisDP iv (k + 1)`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Weighted interval structure | `Interval` |
| Compatibility, finish-time sorting, positive duration | `Compatible`, `SortedByFinish`, `PositiveDuration` |
| Schedule validity & total weight | `Pairwise`, `Nodup`, `ValidSchedule`, `totalWeight` |
| Rightmost compatible predecessor | `prevCompatAux`, `prevCompat` |
| DP optimal value & witness extractor | `wisDP`, `wisWitness` |
| Witness validity & weight agreement | `Algorithms.WeightedIntervalScheduling.wisWitness_valid`, `wisWitness_weight` |
| Global optimality theorem | `Algorithms.WeightedIntervalScheduling.wisDP_optimal` |
| Combined exactness theorem | `Algorithms.WeightedIntervalScheduling.wis_exact` |
