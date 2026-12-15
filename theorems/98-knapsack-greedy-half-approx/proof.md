# 0/1 Knapsack: Modified Greedy 1/2-Approximation

## Historical Context

The **0/1 Knapsack problem**—selecting a maximum-value subset of items subject to a total weight budget $W$—is one of Richard Karp's original 21 NP-complete problems (1972). While the pure greedy algorithm by value-to-weight ratio can perform arbitrarily poorly on 0/1 Knapsack (for instance, taking a tiny item of value $1+\varepsilon$ and blocking a single item of weight $W$ and value $W$), Sartaj Sahni (1975) and Oscar H. Ibarra and Chul E. Kim (1975) observed that taking the better of the greedy prefix and the single highest-value item immediately yields a deterministic $1/2$-approximation (factor-2 upper bound on $\mathrm{OPT}$), forming the first step toward the classic FPTAS for 0/1 Knapsack.

## Theorem Statement

Let `items : List Item` be a list of items with integer weights and values (`Item.weight`, `Item.value`) satisfying:
- **Validity (`ValidItems W items`):** every item $x \in \mathrm{items}$ has $0 < x.\mathrm{weight} \le W$;
- **Ratio-Sortedness (`RatioSorted items`):** items are ordered in non-increasing value-to-weight ratio, expressed without division via exact cross-multiplication: $v_i w_j \ge v_j w_i$ for all $i < j$.

Define `greedySplit W items` to scan `items` in order, collecting the maximal prefix `pref` that fits within remaining capacity until either all items fit (`none`) or a first *overflow item* `some k` does not fit (`totalWeight pref ≤ W < totalWeight pref + k.weight`). Let
$$\mathrm{approxKnapsack}(\mathrm{items}, W) = \max\bigl(\mathrm{greedyPrefixVal}(W, \mathrm{items}),\, \mathrm{maxSingleVal}(\mathrm{items})\bigr).$$

**Theorem (0/1 Knapsack Modified Greedy 1/2-Approximation).** For every feasible 0/1 Knapsack solution `sub` (`Feasible W items sub`, meaning `Sublist sub items` and `totalWeight sub ≤ W`):
1. *(Prefix + Overflow Upper Bound, `prefix_overflow_upper_bound`)*
   $$\mathrm{totalValue}(\mathrm{sub}) \le \mathrm{greedyPrefixVal}(W, \mathrm{items}) + \mathrm{overflowVal}(W, \mathrm{items}).$$
2. *(1/2-Approximation Guarantee, `knapsack_half_approx`)*
   $$\mathrm{totalValue}(\mathrm{sub}) \le 2 \cdot \mathrm{approxKnapsack}(\mathrm{items}, W).$$

## Proof Overview

1. **Greedy Split Specification (`greedySplit_spec`):** By structural induction on `items` generalizing $W$, either all items fit (`pref = items` and `totalWeight items ≤ W`), or `items = pref ++ k :: suffix` with `totalWeight pref ≤ W < totalWeight pref + k.weight`.
2. **Sublist Splitting & Complementation (`sublist_append_split`, `sublist_complement`):** When an overflow item `k` exists, any feasible sublist `sub` splits into `sub₁` (a sublist of `pref`) and `sub₂` (a sublist of `k :: suffix`) preserving total weight and value. Moreover, `pref` splits into `sub₁` and its complement `missing` (`totalWeight pref = totalWeight sub₁ + totalWeight missing`, and similarly for value).
3. **Exact Cross-Multiplied Ratio Exchange (`ratioSorted_pivot`, `sum_ratio_ge`, `sum_ratio_le`):** Because `items = pref ++ k :: suffix` is `RatioSorted`, every item in `missing ⊆ pref` has ratio $\ge v_k / w_k$, while every item in `sub₂ ⊆ k :: suffix` has ratio $\le v_k / w_k$. Summing cross-multiplied inequalities gives:
   $$\mathrm{totalValue}(\mathrm{missing}) \cdot w_k \ge v_k \cdot \mathrm{totalWeight}(\mathrm{missing}) \quad\text{and}\quad v_k \cdot \mathrm{totalWeight}(\mathrm{sub}_2) \ge \mathrm{totalValue}(\mathrm{sub}_2) \cdot w_k.$$
   From `totalWeight sub₁ + totalWeight sub₂ ≤ W < totalWeight sub₁ + totalWeight missing + w_k`, we obtain `totalWeight sub₂ ≤ totalWeight missing + w_k`. Multiplying by $v_k$ and chaining with the two ratio sums gives
   $$\mathrm{totalValue}(\mathrm{sub}_2) \cdot w_k \le (\mathrm{totalValue}(\mathrm{missing}) + v_k) \cdot w_k.$$
   Canceling $w_k > 0$ (`Nat.le_of_mul_le_mul_right`) yields $\mathrm{totalValue}(\mathrm{sub}_2) \le \mathrm{totalValue}(\mathrm{missing}) + v_k$, and adding $\mathrm{totalValue}(\mathrm{sub}_1)$ establishes `prefix_overflow_upper_bound`.
4. **1/2-Approximation (`knapsack_half_approx`):** Since the overflow item `k` belongs to `items`, `overflowVal W items ≤ maxSingleVal items` (`le_maxSingleVal`). Bounding both `greedyPrefixVal W items` and `maxSingleVal items` above by their maximum `approxKnapsack items W` gives `totalValue sub ≤ 2 * approxKnapsack items W`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.KnapsackGreedy`) |
|---|---|
| Knapsack item & weight/value totals | `Item`, `totalWeight`, `totalValue`, `totalWeight_append`, `totalValue_append` |
| Validity & cross-multiplied ratio sorting | `ValidItems`, `RatioSorted`, `ratioSorted_pivot` |
| Sublist relation, splitting, complementation | `Sublist`, `sublist_mem`, `sublist_totalValue_le`, `sublist_append_split`, `sublist_complement` |
| Feasible 0/1 Knapsack solution | `Feasible` |
| Greedy prefix + overflow split & modified greedy | `greedySplit`, `greedyPrefixVal`, `overflowVal`, `maxSingleVal`, `approxKnapsack` |
| Structural specification of `greedySplit` | `greedySplit_spec` |
| Summed cross-multiplied ratio bounds | `sum_ratio_ge`, `sum_ratio_le` |
| (1) Prefix + Overflow Upper Bound | `prefix_overflow_upper_bound` |
| (2) Modified Greedy 1/2-Approximation | `knapsack_half_approx` |
