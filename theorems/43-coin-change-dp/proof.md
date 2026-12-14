# Minimum Coin Change Dynamic Programming: Exact Optimality

## Historical Context

The minimum coin change problem—making exact change for a target amount $T$ using the fewest coins from a given set of positive denominations—is one of the foundational problems of combinatorial optimization and dynamic programming. While greedy selection works only for *canonical* coin systems (characterized by Chang and Gill 1970, Wright 1975, and Pearson 2005), the general problem is solved exactly for every positive denomination system by the classic $O(T \cdot |\mathrm{coins}|)$ dynamic programming recurrence (Bellman 1957, CLRS).

## Theorem Statement

Let `coins : List Nat` be a list of positive coin denominations (`∀ c ∈ coins, 0 < c`). A coin combination `combo : List Nat` is *valid* for `target : Nat` (`Valid coins target combo`) if every coin in `combo` belongs to `coins` (`AllIn coins combo`) and `sumCoins combo = target`.

Define the dynamic programming recurrence `minCoins coins target : Option Nat` (`none` representing $+\infty$, i.e., infeasibility):
- $\mathrm{minCoins}(\mathrm{coins}, 0) = \mathrm{some}\ 0$,
- $\mathrm{minCoins}(\mathrm{coins}, t + 1) = \min_{\substack{c \in \mathrm{coins} \\ 0 < c \le t + 1}} \bigl(\mathrm{minCoins}(\mathrm{coins}, t + 1 - c) + 1\bigr)$,
along with the witness-constructing recurrence `minCoinsWitness coins target : Option (List Nat)`.

**Theorem (Exact Optimality of Minimum Coin Change DP).** For every `coins : List Nat` with `∀ c ∈ coins, 0 < c` and every `target : Nat`:
1. **Witness Validity & Length Agreement:** Whenever `minCoinsWitness coins target = some combo`, `Valid coins target combo` holds; moreover `(minCoinsWitness coins target).map List.length = minCoins coins target`.
2. **Soundness:** If `minCoins coins target = some k`, then there exists `combo` such that `Valid coins target combo` and `combo.length = k`.
3. **Optimality:** If `minCoins coins target = some k`, then for every `combo` with `Valid coins target combo`, `k ≤ combo.length`.
4. **Completeness / Infeasibility:** `minCoins coins target = none ↔ ¬∃ combo, Valid coins target combo`.

## Proof Overview

- **Witness Synchronization (`minCoinsWitness_length`, `minCoinsWitness_valid`):** By strong induction on `target`, the helper `bestWitnessOverCoins` selects a valid combination of minimum length matching `bestOverCoins` on lengths (`optMinList_map_length`), establishing that `minCoinsWitness` always outputs a valid combination whose length equals `minCoins`.
- **Soundness (`minCoins_sound`):** Follows immediately from `minCoinsWitness_length` and `minCoinsWitness_valid`.
- **Optimality (`minCoins_exists_le`, `minCoins_optimal`):** By strong induction on `target`. For `target = 0`, `minCoins = some 0` and $0 \le |\mathrm{combo}|$. For `target = t + 1`, any valid combination must be non-empty (`combo = c :: rest`) since its sum is $t + 1 > 0$. By positivity of `coins`, $0 < c \le t + 1$, so $t + 1 - c < t + 1$ and `rest` is valid for $t + 1 - c$. The induction hypothesis yields `minCoins coins (t + 1 - c) = some k'` with $k' \le |\mathrm{rest}|$, and `bestOverCoins_le` gives `minCoins coins (t + 1) = some k` with $k \le k' + 1 \le |\mathrm{combo}|$.
- **Completeness / Infeasibility (`minCoins_none_iff`):** Combining `minCoins_exists_le` and `minCoins_sound` proves that `none` is returned if and only if no valid combination exists.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Coin sum & validity predicate | `sumCoins`, `AllIn`, `Valid` |
| Optional minimum (`+∞`-extended) | `optMin`, `optMinList` |
| DP value recurrence | `bestOverCoins`, `minCoins` |
| DP witness recurrence | `bestWitnessOverCoins`, `minCoinsWitness` |
| Witness validity & length match | `minCoinsWitness_valid`, `minCoinsWitness_length` |
| Soundness theorem | `Algorithms.CoinChangeDP.minCoins_sound` |
| Global optimality theorem | `Algorithms.CoinChangeDP.minCoins_optimal` |
| Infeasibility / completeness theorem | `Algorithms.CoinChangeDP.minCoins_none_iff` |
