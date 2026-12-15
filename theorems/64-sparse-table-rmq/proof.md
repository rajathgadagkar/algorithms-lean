# Sparse Table Range Minimum Query (RMQ): Idempotent $O(1)$ Overlap Correctness

## Historical Context

The Sparse Table algorithm for static Range Minimum Queries (RMQ) was popularized by Michael A. Bender and Martin Farach-Colton in 2000 (*"The LCA Problem Revisited"*, *LATIN 2000*) as a key building block for $O(n)$ preprocessing / $O(1)$ query Lowest Common Ancestor (LCA) and RMQ data structures. Exploiting the idempotence of $\min$ ($\min(x, x) = x$), a Sparse Table precomputes minima over all dyadic intervals of power-of-two lengths $2^k$ in $O(n \log n)$ time, and answers any range minimum query $[l, r]$ in $O(1)$ time by taking the minimum of just two overlapping power-of-two blocks.

## Theorem Statement

Let $a : \mathbb{N} \to \mathbb{N}$ be an array, and let $\mathrm{rangeMin}(a, l, r) = \min_{l \le j \le r} a(j)$ for $l \le r$. Define the Sparse Table `st a k i` by
$$\mathrm{st}(a, 0, i) = a(i), \qquad \mathrm{st}(a, k+1, i) = \min(\mathrm{st}(a, k, i),\; \mathrm{st}(a, k, i + 2^k)),$$
let $\mathrm{log2Floor}(n) = \lfloor \log_2 n \rfloor$ for $n \ge 1$, and define the $O(1)$ query
$$\mathrm{rmq}(a, l, r) = \min\!\big(\mathrm{st}(a, k, l),\; \mathrm{st}(a, k, r + 1 - 2^k)\big), \qquad k = \mathrm{log2Floor}(r - l + 1).$$

Then:

1. **Sparse Table Specification (`st_spec`):**
   For all $k, i \in \mathbb{N}$,
   $$\mathrm{st}(a, k, i) = \mathrm{rangeMin}(a, i, i + 2^k - 1).$$
2. **Overlap Coverage Lemma (`rmq_overlap_coverage`):**
   For all $l \le r$ with $k = \mathrm{log2Floor}(r - l + 1)$,
   $$l + 2^k \ge r + 1 - 2^k \quad\text{and}\quad r + 1 - 2^k \ge l,$$
   meaning the two blocks $[l, l + 2^k - 1]$ and $[r + 1 - 2^k, r]$ both lie inside $[l, r]$ and overlap (or touch) to cover $[l, r]$.
3. **Exact $O(1)$ RMQ Correctness (`rmq_correct`):**
   For all $l \le r$,
   $$\mathrm{rmq}(a, l, r) = \mathrm{rangeMin}(a, l, r).$$

## Proof Overview

- **Idempotent Overlap Union (`rangeMin_union_overlap`):** From the lower-bound (`rangeMin_le`) and witness (`rangeMin_exists`) characterizations of `rangeMin`, we prove by antisymmetry that whenever two nonempty intervals $[l_1, r_1]$ and $[l_2, r_2]$ satisfy $l_1 \le l_2 \le r_1 + 1$ and $r_1 \le r_2$,
  $$\min(\mathrm{rangeMin}(a, l_1, r_1),\, \mathrm{rangeMin}(a, l_2, r_2)) = \mathrm{rangeMin}(a, l_1, r_2).$$
- **Sparse Table Specification (`st_spec`):** Induction on $k$ applies `rangeMin_union_overlap` to the adjacent dyadic halves $[i, i + 2^k - 1]$ and $[i + 2^k, i + 2^{k+1} - 1]$.
- **Logarithm Bounds & RMQ Exactness (`log2Floor_spec`, `rmq_overlap_coverage`, `rmq_correct`):** Strong induction on $n \ge 1$ establishes $2^k \le n < 2^{k+1}$ for $k = \mathrm{log2Floor}(n)$. Setting $n = r - l + 1$ yields $2^k \le r - l + 1 < 2\cdot 2^k$, which directly gives $l \le r + 1 - 2^k \le l + 2^k$ and $(r + 1 - 2^k) + 2^k - 1 = r$. Applying `st_spec` twice and `rangeMin_union_overlap` once closes `rmq_correct`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.SparseTableRMQ`) |
|---|---|
| Range minimum specification | `rangeMinLen`, `rangeMin`, `rangeMin_le`, `rangeMin_exists` |
| Idempotent overlap union lemma | `rangeMin_union_overlap` |
| Sparse table recurrence & spec | `st`, `st_spec` |
| Floor $\log_2$ & bounds | `log2Floor`, `log2Floor_spec` |
| $O(1)$ RMQ, overlap coverage & exactness | `rmq`, `rmq_overlap_coverage`, `rmq_correct` |
