# Fractional Knapsack: Greedy Ratio-Order Optimality

## Historical Context

In 1957, George B. Dantzig (*Discrete-Variable Extremum Problems*, Operations Research, Vol. 5, No. 2, pp. 266–277) analyzed the continuous relaxation of the 0–1 knapsack problem — now known as the **Fractional Knapsack Problem** — and observed that sorting items in non-increasing order of value-to-weight ratio $v_i / w_i$ and greedily filling the knapsack until capacity $W$ is reached produces an exact optimal solution. This result is a cornerstone of both greedy algorithm design and linear programming duality.

## Theorem Statement

Let `NNRat` denote exact non-negative rationals $p / q$ ($p \in \mathbb{N}, q \in \mathbb{N}_{>0}$) ordered by cross-multiplication ($p_1 / q_1 \le p_2 / q_2 \iff p_1 q_2 \le p_2 q_1$), with zero floating-point approximations. An `Item` has positive weight $w_i > 0$ and non-negative value $v_i \ge 0$. A list of items `items` is **ratio-sorted** (`RatioSorted items`) if every earlier item $a$ and later item $b$ satisfy $b.v \cdot a.w \le a.v \cdot b.w$ (i.e., $a.v / a.w \ge b.v / b.w$).

An allocation `xs : List NNRat` is **feasible** (`Feasible W items xs`) for capacity $W \in \mathbb{N}$ if $|xs| = |\text{items}|$, every $x_i \le 1$, and $\sum_i x_i w_i \le W$. The **greedy allocation** `greedyKnapsack W items` takes $g_i = 1$ while $w_i \le \text{rem}$, then $g_k = \text{rem} / w_k$ for the first item exceeding remaining capacity, and $g_j = 0$ thereafter.

**Theorem (Fractional Knapsack Optimality, Dantzig 1957).** For any capacity $W \in \mathbb{N}$ and ratio-sorted list `items`:
1. `greedyKnapsack W items` is feasible (`Feasible W items (greedyKnapsack W items)`).
2. For every feasible fractional allocation `xs`,
   $$\sum_i x_i v_i \le \sum_i g_i v_i.$$

## Proof Overview

1. **Exact Non-Negative Rational Arithmetic (`NNRat`):** We define `NNRat` with exact addition, multiplication, cross-multiplied order `≤`, and rational equivalence `equiv`, proving transitivity, monotonicity, additive cancellation (`le_of_add_le_add_right`), positive multiplicative cancellation (`le_of_mul_le_mul_ofNat_right`), and distributivity.
2. **Feasibility (`greedyKnapsack_feasible`):** By structural induction on `items`, every greedy fraction lies in $[0, 1]$ and the total greedy weight is at most $W$.
3. **Full-Fit Case (`greedyKnapsack_optimal_of_fits`):** If $\sum_i w_i \le W$, then $g_i = 1$ for every item, so $x_i \le 1 = g_i$ yields $\sum_i x_i v_i \le \sum_i g_i v_i$ directly.
4. **Threshold / LP-Duality Case (`greedyKnapsack_duality_lemma`):** If $W < \sum_i w_i$, structural induction on `items` produces the unique threshold (fractional) item `piv` $\in \text{items}$ such that:
   - the greedy solution saturates capacity: $W \le \sum_i g_i w_i$, and
   - for every allocation `xs` with $x_i \le 1$, the subtraction-free Lagrangian inequality holds:
     $$\left(\sum_i x_i v_i\right) w_{\text{piv}} + \left(\sum_i g_i w_i\right) v_{\text{piv}} \le \left(\sum_i g_i v_i\right) w_{\text{piv}} + \left(\sum_i x_i w_i\right) v_{\text{piv}}.$$
     - For items before `piv`, $g_i = 1 \ge x_i$ and $v_i w_{\text{piv}} \ge v_{\text{piv}} w_i$ (`NNRat.exchange_take_one`).
     - For `piv` itself, both sides are algebraically equivalent.
     - For items after `piv`, $g_i = 0$ and $v_i w_{\text{piv}} \le v_{\text{piv}} w_i$ (`tail_value_le_weight_ratio`).
   Combining $\sum_i x_i w_i \le W \le \sum_i g_i w_i$, cancelling $\left(\sum_i g_i w_i\right) v_{\text{piv}}$, and dividing by $w_{\text{piv}} > 0$ yields $\sum_i x_i v_i \le \sum_i g_i v_i$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.FractionalKnapsack`) |
|---|---|
| Exact non-negative rationals | `NNRat`, `NNRat.le`, `NNRat.equiv` |
| Subtraction-free exchange inequality | `NNRat.exchange_take_one` |
| Knapsack item & ratio ordering | `Item`, `RatioGe`, `RatioSorted` |
| Feasibility & objective functions | `totalWeight`, `totalValue`, `Feasible` |
| Greedy ratio-order algorithm | `greedyKnapsack` |
| Feasibility of greedy allocation | `greedyKnapsack_feasible` |
| Threshold / LP-duality inequality | `greedyKnapsack_duality_lemma` |
| Fractional Knapsack Optimality Theorem | `fractional_knapsack_optimal` |
