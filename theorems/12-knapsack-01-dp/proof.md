# 0/1 Knapsack Dynamic Programming: Exact Optimality

## Historical Context

The 0/1 Knapsack problem is one of the cornerstone problems of combinatorial optimization and dynamic programming. Formulated in the 1950s and solved via dynamic programming by Richard Bellman (1957) in *Dynamic Programming*, it asks for a subset of items—each with an integer weight and value, selectable at most once—maximizing total value subject to a capacity constraint.

While the decision version of 0/1 Knapsack is NP-complete (Karp 1972), Bellman's dynamic programming recurrence runs in pseudo-polynomial time $O(nW)$ (where $n$ is the number of items and $W$ is the knapsack capacity) and yields an exact optimal solution together with a constructive witness subset.

## Theorem Statement

Let an item be a pair $(w, v) \in \mathbb{N} \times \mathbb{N}$ (`Item`). Given a list of items `items` and capacity $C \in \mathbb{N}$, a selection `sub` is *feasible* if `Sublist sub items` and $\mathrm{totalWeight}(\mathrm{sub}) \le C$.

Define Bellman's DP recurrence `knapsackDP`:
$$\mathrm{knapsackDP}([], C) = 0,$$
$$\mathrm{knapsackDP}((w, v) :: \mathrm{rest}, C) = \begin{cases} \max\bigl(\mathrm{knapsackDP}(\mathrm{rest}, C),\, v + \mathrm{knapsackDP}(\mathrm{rest}, C - w)\bigr) & \text{if } w \le C, \\ \mathrm{knapsackDP}(\mathrm{rest}, C) & \text{if } w > C, \end{cases}$$
and let `knapsackWitness items cap` extract a subset achieving the DP value.

**Theorem (0/1 Knapsack Exact Optimality).** For every list of items `items` and capacity $C \in \mathbb{N}$:
1. **Witness Feasibility:** `Sublist (knapsackWitness items C) items` and $\mathrm{totalWeight}(\mathrm{knapsackWitness}(\mathrm{items}, C)) \le C$.
2. **Witness Attainment:** $\mathrm{totalValue}(\mathrm{knapsackWitness}(\mathrm{items}, C)) = \mathrm{knapsackDP}(\mathrm{items}, C)$.
3. **Exact Optimality:** For every `sub` with `Sublist sub items` and $\mathrm{totalWeight}(\mathrm{sub}) \le C$,
$$\mathrm{totalValue}(\mathrm{sub}) \le \mathrm{knapsackDP}(\mathrm{items}, C).$$

## Proof Overview

All properties are proved by structural induction on the item list `items`, generalizing over the capacity $C$:

1. **Witness Feasibility & Attainment (`knapsackWitness_sublist`, `knapsackWitness_weight`, `knapsackWitness_value`):**
   - For `items = []`, the witness is `[]`, which is a sublist with weight $0 \le C$ and value $0 = \mathrm{knapsackDP}([], C)$.
   - For `item :: rest`, if `item.weight ≤ C` and taking the item achieves at least the value of skipping it, the witness prepends `item` to `knapsackWitness rest (C - item.weight)`. By the induction hypothesis, its weight is $\mathrm{item.weight} + \mathrm{totalWeight}(\dots) \le \mathrm{item.weight} + (C - \mathrm{item.weight}) = C$, and its value equals $\mathrm{item.value} + \mathrm{knapsackDP}(\mathrm{rest}, C - \mathrm{item.weight}) = \mathrm{knapsackDP}(\mathrm{item} :: \mathrm{rest}, C)$. Otherwise, the witness skips `item` and satisfies the invariant directly by the induction hypothesis.

2. **Exact Optimality (`knapsackDP_optimal`):**
   - For `items = []`, the only sublist is `[]`, which has value $0 \le 0$.
   - For `item :: rest`, invert `Sublist sub (item :: rest)`:
     - *Skip case (`Sublist sub rest`):* By the induction hypothesis on `rest` and $C$, $\mathrm{totalValue}(\mathrm{sub}) \le \mathrm{knapsackDP}(\mathrm{rest}, C) \le \mathrm{knapsackDP}(\mathrm{item} :: \mathrm{rest}, C)$.
     - *Take case (`sub = item :: sub'` with `Sublist sub' rest`):* From $\mathrm{item.weight} + \mathrm{totalWeight}(\mathrm{sub}') \le C$, we deduce $\mathrm{item.weight} \le C$ and $\mathrm{totalWeight}(\mathrm{sub}') \le C - \mathrm{item.weight}$. Applying the induction hypothesis to `sub'` and capacity $C - \mathrm{item.weight}$ gives $\mathrm{totalValue}(\mathrm{sub}') \le \mathrm{knapsackDP}(\mathrm{rest}, C - \mathrm{item.weight})$, and adding `item.value` bounds $\mathrm{totalValue}(\mathrm{sub})$ by $\mathrm{knapsackDP}(\mathrm{item} :: \mathrm{rest}, C)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Item $(w, v)$ | `Algorithms.Knapsack01DP.Item` |
| Subset selection (`Sublist sub items`) | `Algorithms.Knapsack01DP.Sublist` |
| Total weight / total value | `Algorithms.Knapsack01DP.totalWeight`, `totalValue` |
| Bellman DP recurrence | `Algorithms.Knapsack01DP.knapsackDP` |
| Constructive witness extractor | `Algorithms.Knapsack01DP.knapsackWitness` |
| Capacity monotonicity | `Algorithms.Knapsack01DP.knapsackDP_mono` |
| Witness feasibility and attainment | `knapsackWitness_sublist`, `knapsackWitness_weight`, `knapsackWitness_value` |
| Exact optimality | `Algorithms.Knapsack01DP.knapsackDP_optimal` |
| Combined correctness theorem | `Algorithms.Knapsack01DP.knapsack_dp_correct` |
