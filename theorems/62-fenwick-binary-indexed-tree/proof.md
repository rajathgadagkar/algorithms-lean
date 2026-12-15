# Fenwick Tree (Binary Indexed Tree): Prefix-Sum & Point-Update Correctness

## Historical Context

The Fenwick tree—also known as a Binary Indexed Tree (BIT)—was introduced by Peter M. Fenwick in 1994 (*"A New Data Structure for Cumulative Frequency Tables"*, *Software: Practice and Experience*, 24(3):327–336) for arithmetic coding. By storing partial sums over dyadic intervals $(i - \mathrm{lsb}(i), i]$ in a flat 1-indexed array of length $n$, Fenwick trees support both prefix-sum queries and point updates in $O(\log n)$ time with zero pointer overhead and minimal constants, using only the arithmetic operations $i \mapsto i - \mathrm{lsb}(i)$ and $i \mapsto i + \mathrm{lsb}(i)$.

## Theorem Statement

Let $\mathrm{lsb}(n)$ denote the lowest set bit of $n \in \mathbb{N}$ ($\mathrm{lsb}(0) = 0$, $\mathrm{lsb}(2k+1) = 1$, $\mathrm{lsb}(2k) = 2\cdot\mathrm{lsb}(k)$), and let $\mathrm{bitLength}(n)$ denote the binary bit-length of $n$ ($\mathrm{bitLength}(0) = 0$, $\mathrm{bitLength}(n) = \lfloor\log_2 n\rfloor + 1$ for $n > 0$).

For a 1-indexed array $a : \mathbb{N} \to \mathbb{Z}$, define its prefix sum $\mathrm{prefixSum}(a, k) = \sum_{j=1}^k a(j)$, its half-open range sum $\mathrm{rangeSum}(a, \ell, r) = \mathrm{prefixSum}(a, r) - \mathrm{prefixSum}(a, \ell)$, and the Fenwick tree invariant:
$$\mathrm{IsFenwick}(n, a, \mathit{bit}) \;\iff\; \forall i \in \{1, \dots, n\},\; \mathit{bit}(i) = \mathrm{rangeSum}(a, i - \mathrm{lsb}(i), i).$$

Define `prefixQuery bit i` (summing `bit i` while stepping $i \mapsto i - \mathrm{lsb}(i)$ until $i = 0$) and `pointAdd bit n k delta` (adding `delta` to `bit k` while stepping $k \mapsto k + \mathrm{lsb}(k)$ while $k \le n$). Then:

1. **Prefix-Query Exactness (`prefixQuery_correct`):**
   If $\mathrm{IsFenwick}(n, a, \mathit{bit})$, then for all $i \le n$,
   $$\mathrm{prefixQuery}(\mathit{bit}, i) = \mathrm{prefixSum}(a, i) = \sum_{j=1}^{i} a(j).$$
2. **Update Trajectory Characterization (`covers_iff_step`, `pointAdd_apply`):**
   Define $\mathrm{Covers}(j, \mathit{idx}) \iff j - \mathrm{lsb}(j) < \mathit{idx} \le j$. For all $1 \le k < j$,
   $$\mathrm{Covers}(j, k) \iff \mathrm{Covers}(j, k + \mathrm{lsb}(k)),$$
   and consequently `pointAdd bit n k delta j` increments `bit j` by `delta` if and only if $1 \le k$ and $\mathrm{Covers}(j, k)$ (for all $j \le n$).
3. **Point-Update Invariance (`pointAdd_preserves_isFenwick`):**
   If $\mathrm{IsFenwick}(n, a, \mathit{bit})$, then for every $\mathit{idx} \in \mathbb{N}$ and $\delta \in \mathbb{Z}$,
   $$\mathrm{IsFenwick}(n,\, \mathrm{arrayAdd}(a, \mathit{idx}, \delta),\, \mathrm{pointAdd}(\mathit{bit}, n, \mathit{idx}, \delta)).$$
4. **Logarithmic Step Bounds (`prefixQuerySteps_le`, `pointAddSteps_le`):**
   Both `prefixQuery` (for $i \le n$) and `pointAdd` take at most $\mathrm{bitLength}(n) + 1$ steps (in fact at most $\mathrm{bitLength}(n)$).

## Proof Overview

- **Arithmetic of `lsb` and `tz`:** We define the trailing-zero count `tz n` and prove `lsb n = 2 ^ tz n` for $n > 0$, `lsb n ∣ n`, `(n / lsb n) % 2 = 1`, and `2 * lsb k ∣ k + lsb k`, which implies `2 * lsb k ≤ lsb (k + lsb k)` and `tz k < tz (k + lsb k)`.
- **Prefix-Query Exactness:** Strong induction on $i$ telescopes $\mathrm{rangeSum}(a, i - \mathrm{lsb}(i), i) + \mathrm{prefixSum}(a, i - \mathrm{lsb}(i)) = \mathrm{prefixSum}(a, i)$.
- **Point-Update Invariance:** The core lemma `covers_iff_step` proves that for $1 \le k < j$, $j - \mathrm{lsb}(j) < k < j$ forces $\mathrm{tz}(k) < \mathrm{tz}(j)$ (otherwise $\mathrm{lsb}(j) \mid k$, contradicting $j - \mathrm{lsb}(j) < k < j$), hence $2\cdot\mathrm{lsb}(k) \mid j$ and $k + \mathrm{lsb}(k) \le j$. Conversely, $j - \mathrm{lsb}(j) < k + \mathrm{lsb}(k) \le j$ forces $2\cdot\mathrm{lsb}(k) \mid j - \mathrm{lsb}(j)$, so $(j - \mathrm{lsb}(j)) + 2\cdot\mathrm{lsb}(k) \le k + \mathrm{lsb}(k)$ and hence $j - \mathrm{lsb}(j) < k$. Strong induction on $n + 1 - k$ yields `pointAdd_apply`, matching `rangeSum_arrayAdd` pointwise.
- **Logarithmic Steps:** Each step of `prefixQuery` decrements `popcount i` by $1$, giving $\mathrm{prefixQuerySteps}(i) = \mathrm{popcount}(i) \le \mathrm{bitLength}(i) \le \mathrm{bitLength}(n)$. Each step of `pointAdd` strictly increases `tz k` while maintaining $\mathrm{tz}(k) < \mathrm{bitLength}(n)$ (since $2^{\mathrm{tz}(k)} \le k \le n < 2^{\mathrm{bitLength}(n)}$), bounding `pointAddSteps n k` by $\mathrm{bitLength}(n) - \mathrm{tz}(k) \le \mathrm{bitLength}(n)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.FenwickTree`) |
|---|---|
| Lowest set bit, trailing zeros, popcount, bit-length | `lsb`, `tz`, `popcount`, `bitLength` |
| Prefix sum, range sum, Fenwick invariant | `prefixSum`, `rangeSum`, `IsFenwick` |
| Prefix query & point update | `prefixQuery`, `arrayAdd`, `pointAdd` |
| Prefix-query exactness | `prefixQuery_correct` |
| Coverage characterization & pointwise update spec | `Covers`, `covers_iff_step`, `pointAdd_apply` |
| Point-update invariance | `prefixSum_arrayAdd`, `rangeSum_arrayAdd`, `pointAdd_preserves_isFenwick` |
| Logarithmic step bounds | `prefixQuerySteps`, `pointAddSteps`, `prefixQuerySteps_le`, `pointAddSteps_le` |
