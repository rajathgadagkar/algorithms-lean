# Segment Tree: Range-Sum Query & Point-Update Correctness

## Historical Context

Segment trees were introduced by Jon Louis Bentley in 1977 (*"Solutions to Klee's Rectangle Problems"*, Carnegie Mellon University technical report) to answer dynamic interval and range queries in computational geometry. By recursively partitioning an index interval $[l, r]$ at its midpoint $m = \lfloor (l + r)/2 \rfloor$ and caching the aggregate (here, sum) of each dyadic sub-interval at every tree node, a segment tree supports both range-aggregate queries and point updates in $O(\log n)$ time with $O(n)$ space.

## Theorem Statement

Let $a : \mathbb{N} \to \mathbb{N}$ be an array function, let $\mathrm{rangeSum}(a, lo, hi) = \sum_{i = lo}^{hi} a(i)$ (and $0$ if $hi < lo$), and let $\mathrm{updateFn}(a, idx, val)$ denote $a[idx := val]$. Let `SegTree` be the inductive binary segment tree type (`leaf idx val | node lo hi sum left right`) with invariant `Valid a lo hi t` asserting that every node covers its recursive midpoint split and caches $\mathrm{rangeSum}(a, lo, hi)$.

Then:
1. **Build Correctness (`build_valid`, `build_nodeSum`):**
   For every $lo \le hi$, $\mathrm{Valid}(a, lo, hi, \mathrm{build}(a, lo, hi))$ and $\mathrm{nodeSum}(\mathrm{build}(a, lo, hi)) = \mathrm{rangeSum}(a, lo, hi)$.
2. **Range-Sum Query Correctness (`query_spec`, `query_correct`):**
   If $\mathrm{Valid}(a, lo, hi, t)$, then for every query interval $[ql, qr]$,
   $$\mathrm{query}(ql, qr, t) = \begin{cases} \mathrm{rangeSum}(a, \max(lo, ql), \min(hi, qr)) & \text{if } \max(lo, ql) \le \min(hi, qr), \\ 0 & \text{otherwise.} \end{cases}$$
   In particular, whenever $lo \le ql \le qr \le hi$, $\mathrm{query}(ql, qr, t) = \mathrm{rangeSum}(a, ql, qr)$.
3. **Point-Update Correctness (`update_valid`):**
   If $\mathrm{Valid}(a, lo, hi, t)$, then $\mathrm{Valid}(\mathrm{updateFn}(a, idx, val), lo, hi, \mathrm{update}(idx, val, t))$.
4. **Logarithmic Height Bound (`build_height_le_of_le_pow2`, `build_height_log2`):**
   For every $lo \le hi$ with $n = hi - lo + 1$:
   - If $n \le 2^k$, then $\mathrm{height}(\mathrm{build}(a, lo, hi)) \le k + 1$.
   - Unconditionally, $\mathrm{height}(\mathrm{build}(a, lo, hi)) \le \lfloor \log_2 n \rfloor + 2$.

## Proof Overview

- **Range-Sum Algebra:** Defining `rangeSumLen a lo len` by recursion on `len` makes interval splitting (`rangeSum_split`) and out-of-range invariance (`rangeSum_update_out`) straightforward inductions.
- **Build & Query:** `build_valid` proceeds by functional induction on `build` (which terminates on $hi - lo$). `query_spec` proceeds by structural induction on $t$, handling disjoint, fully covered, and partially overlapping intervals by splitting $[\max(lo, ql), \min(hi, qr)]$ at $mid = (lo + hi)/2$.
- **Point Update:** `valid_update_out` shows that any subtree whose interval excludes `idx` remains valid under `updateFn a idx val` without modification. `update_valid` then descends into the unique child containing `idx` and recomputes the parent sum via `rangeSum_split`.
- **Logarithmic Height:** By induction on $k$, if $hi - lo + 1 \le 2^{k+1}$, both sub-intervals $[lo, mid]$ and $[mid + 1, hi]$ have length $\le 2^k$, so both child trees have height $\le k + 1$ and the parent has height $\le k + 2$. Substituting $k = \lfloor \log_2 n \rfloor + 1$ (since $n < 2^{\lfloor \log_2 n \rfloor + 1}$) gives $\mathrm{height} \le \lfloor \log_2 n \rfloor + 2$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.SegmentTreeRangeQuery`) |
|---|---|
| Inclusive range sum & array update | `rangeSumLen`, `rangeSum`, `updateFn` |
| Segment tree type, root sum & height | `SegTree`, `nodeSum`, `height` |
| Node-sum structural invariant | `Valid`, `valid_nodeSum` |
| Operations | `build`, `query`, `update` |
| Build correctness | `build_valid`, `build_nodeSum` |
| Range-sum query correctness | `query_spec`, `query_correct` |
| Point-update correctness | `valid_update_out`, `update_valid` |
| Logarithmic height bound | `build_height_le_of_le_pow2`, `build_height_log2` |
