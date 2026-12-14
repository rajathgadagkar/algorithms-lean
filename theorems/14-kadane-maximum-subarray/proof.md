# Kadane's Maximum Subarray Algorithm: Linear-Time Optimality

## Historical Context

The maximum subarray problem was originally proposed by Ulf Grenander (1977) as a simplified 1D model for maximum-likelihood pattern estimation in digitized images. After Grenander's $O(n^3)$ and $O(n^2)$ algorithms and Michael Shamos's $O(n \log n)$ divide-and-conquer solution, Jay Kadane (Carnegie Mellon University) devised an optimal $O(n)$-time, $O(1)$-space single-pass algorithm in under a minute, popularized by Jon Bentley in his 1984 *Programming Pearls* column in *Communications of the ACM*.

Kadane's algorithm is the canonical example of linear-time dynamic programming with $O(1)$ state compression: maintaining only the maximum suffix sum ending at the current position (`bestEndingHere`) and the global maximum subarray sum seen so far (`bestSoFar`).

## Theorem Statement

Let $xs : \mathrm{List}\ \mathbb{Z}$. A list `sub` is a *contiguous subarray* of $xs$ (`IsSubarray sub xs`) if there exist lists `pre` and `suf` such that $xs = \mathrm{pre} \mathbin{+\!+} \mathrm{sub} \mathbin{+\!+} \mathrm{suf}$. In Bentley's classic formulation, the empty subarray `[]` (with sum $0$) is permitted, so the maximum subarray sum is always $\ge 0$.

Define Kadane's single-pass update:
$$\mathrm{kadaneStep}((\mathrm{cur}, \mathrm{best}), x) = \bigl(\max(0, \mathrm{cur} + x),\; \max(\mathrm{best}, \max(0, \mathrm{cur} + x))\bigr),$$
and let $\mathrm{kadane}(xs) = (\mathrm{kadaneAux}\ (0, 0)\ xs).2$.

**Theorem (Kadane's Algorithm Optimality).** For every list $xs : \mathrm{List}\ \mathbb{Z}$:
1. **Attainability:** There exists a contiguous subarray $\mathrm{sub}$ of $xs$ (`IsSubarray sub xs`) such that $\mathrm{sumList}(\mathrm{sub}) = \mathrm{kadane}(xs)$.
2. **Upper Bound:** For every contiguous subarray $\mathrm{sub}$ of $xs$, $\mathrm{sumList}(\mathrm{sub}) \le \mathrm{kadane}(xs)$.
3. **Nonnegativity:** $0 \le \mathrm{kadane}(xs)$.

## Proof Overview

The proof establishes a four-part loop invariant `KadaneInv pref (cur, best)` over the prefix `pref` processed so far:
1. `cur` is attained by some suffix `suf` of `pref`, and bounds the sum of every suffix of `pref`.
2. `best` is attained by some contiguous subarray `sub` of `pref`, and bounds the sum of every contiguous subarray of `pref`.

- **Base case (`kadaneInv_nil`):** For `pref = []` and state `(0, 0)`, the only suffix and subarray is `[]` with sum $0$.
- **Inductive step (`kadaneInv_step`):** Extending `pref` by $x$ to `pref ++ [x]`:
  - Every suffix of `pref ++ [x]` is either `[]` (sum $0$) or `suf' ++ [x]` for a suffix `suf'` of `pref` (sum $\mathrm{sumList}(\mathrm{suf}') + x \le \mathrm{cur} + x$). Hence $\mathrm{cur}' = \max(0, \mathrm{cur} + x)$ is both attained by a suffix of `pref ++ [x]` and an upper bound over all suffixes of `pref ++ [x]`.
  - Every contiguous subarray of `pref ++ [x]` is either a contiguous subarray of `pref` (sum $\le \mathrm{best}$) or a suffix of `pref ++ [x]` (sum $\le \mathrm{cur}'$). Hence $\mathrm{best}' = \max(\mathrm{best}, \mathrm{cur}')$ is both attained by a subarray of `pref ++ [x]` and an upper bound over all subarrays of `pref ++ [x]`.
- **Termination (`kadaneAux_inv`, `kadane_optimal`):** By induction on the remaining list `rest`, running `kadaneAux` from `pref = []` with `(0, 0)` establishes `KadaneInv xs (kadaneAux (0, 0) xs)`, yielding both attainability and the upper bound for `kadane xs`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Subarray sum | `Algorithms.KadaneMaximumSubarray.sumList` |
| Suffix relation (`IsSuffix suf xs`) | `Algorithms.KadaneMaximumSubarray.IsSuffix` |
| Contiguous subarray (`IsSubarray sub xs`) | `Algorithms.KadaneMaximumSubarray.IsSubarray` |
| Kadane step and single-pass scan | `kadaneStep`, `kadaneAux`, `kadane` |
| Loop invariant (`KadaneInv`) | `Algorithms.KadaneMaximumSubarray.KadaneInv` |
| Step preservation lemma | `Algorithms.KadaneMaximumSubarray.kadaneInv_step` |
| Main optimality theorem | `Algorithms.KadaneMaximumSubarray.kadane_optimal` |
| Nonnegativity corollary | `Algorithms.KadaneMaximumSubarray.kadane_nonneg` |
