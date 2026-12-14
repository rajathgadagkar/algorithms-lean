# Online Algorithms & Competitive Analysis: Ski Rental $(2 - 1/B)$-Competitive Bound

## Historical Context

The **Ski Rental Problem** is the canonical rent-or-buy problem in online algorithms and competitive analysis, introduced by Anna Karlin, Mark Manasse, Lyle McGeoch, and Daniel Sleator (1988) in their foundational study of snoopy caching protocols. A skier does not know in advance how many days $T \ge 1$ the ski season will last. Each day, renting skis costs $1$, whereas buying skis costs $B \ge 1$ once and covers all remaining days at zero additional cost.

In competitive analysis, an online algorithm's cost is compared against the optimal offline cost $\mathrm{OPT}(B, T) = \min(B, T)$ that knows $T$ in advance. The classic **break-even strategy**—rent for $B - 1$ days and buy on day $B$—achieves a deterministic competitive ratio of $2 - 1/B$, and this ratio is strictly optimal among all deterministic online algorithms.

## Theorem Statement

Let $B \ge 1$ be the purchase cost and $T \ge 1$ be the unknown horizon.
- The optimal offline cost is $\mathrm{optCost}(B, T) = \min(B, T)$.
- The deterministic threshold strategy with threshold $k \ge 1$ rents for the first $k - 1$ days and buys on day $k$ if $T \ge k$:
  $$\mathrm{stratCost}(B, k, T) = \begin{cases} T & \text{if } T < k, \\ (k - 1) + B & \text{if } T \ge k. \end{cases}$$
- A general deterministic strategy `Strategy` is either `buyOnDay k` ($k \ge 1$) or `neverBuy` (always rent, cost $T$).

Then:
1. **Upper Bound (`ski_rental_upper_bound`):** For every $B \ge 1$ and $T \ge 1$, the break-even strategy $k = B$ satisfies
   $$B \cdot \mathrm{stratCost}(B, B, T) \le (2B - 1) \cdot \mathrm{optCost}(B, T),$$
   i.e., $\mathrm{stratCost}(B, B, T) / \mathrm{optCost}(B, T) \le 2 - 1/B$, with equality at $T = B$ (`ski_rental_upper_bound_tight`).
2. **Tight Deterministic Lower Bound (`ski_rental_lower_bound`, `ski_rental_general_lower_bound`):** For every $B \ge 1$ and every deterministic strategy (threshold $k \ge 1$ or `neverBuy`), there exists an adversarial horizon $T \ge 1$ such that
   $$B \cdot \mathrm{evalStrategy}(B, s, T) \ge (2B - 1) \cdot \mathrm{optCost}(B, T).$$
3. **Uniqueness of Optimal Threshold (`ski_rental_strict_suboptimal`):** For every $B \ge 2$ and every threshold $k \ge 1$ with $k \ne B$, there exists $T \ge 1$ such that
   $$B \cdot \mathrm{stratCost}(B, k, T) > (2B - 1) \cdot \mathrm{optCost}(B, T).$$

## Proof Overview

- **Upper Bound:** Case split on $T < B$ versus $T \ge B$. When $T < B$, both $\mathrm{stratCost}(B, B, T)$ and $\mathrm{optCost}(B, T)$ equal $T$, and $B \le 2B - 1$ since $B \ge 1$. When $T \ge B$, $\mathrm{stratCost}(B, B, T) = 2B - 1$ and $\mathrm{optCost}(B, T) = B$, yielding exact equality $B(2B - 1) = (2B - 1)B$.
- **Lower Bound:** Against any threshold $k \ge 1$, the adversary terminates the season at $T = k$ (immediately after the algorithm buys).
  - If $k \le B$, then $\mathrm{optCost}(B, k) = k$ and $\mathrm{stratCost}(B, k, k) = k - 1 + B$. Expanding gives
    $$B(k - 1 + B) - (2B - 1)k = B^2 - Bk - B + k = (B - 1)(B - k) \ge 0.$$
  - If $k > B$, then $\mathrm{optCost}(B, k) = B$ and $k - 1 + B \ge 2B > 2B - 1$, so $B(k - 1 + B) > (2B - 1)B$.
  - Against `neverBuy`, choosing $T = 2B$ yields $\mathrm{evalStrategy} = 2B$ and $\mathrm{optCost} = B$, so $B(2B) \ge (2B - 1)B$.
- **Uniqueness:** When $B \ge 2$ and $k \ne B$, either $1 \le k < B$ (giving $(B - 1)(B - k) \ge 1 > 0$) or $k > B$ (giving $k - 1 + B \ge 2B > 2B - 1$), making the inequality strict in both cases.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.SkiRentalOnline`) |
|---|---|
| Optimal offline cost $\min(B, T)$ | `optCost` |
| Deterministic threshold strategy cost | `stratCost` |
| General deterministic online strategy | `Strategy`, `evalStrategy` |
| $(2 - 1/B)$ upper bound & tightness | `ski_rental_upper_bound`, `ski_rental_upper_bound_tight` |
| Tight deterministic lower bound | `ski_rental_lower_bound`, `ski_rental_general_lower_bound` |
| Uniqueness of optimal threshold $k = B$ | `ski_rental_strict_suboptimal` |
