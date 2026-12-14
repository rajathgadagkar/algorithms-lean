# Binary Search: Correctness and $O(\log n)$ Query Complexity

## Historical Context

Binary search is one of the oldest and most fundamental algorithms in computer science. John Mauchly first discussed the idea in his 1946 Moore School Lectures as a method for searching sorted tables. Despite its conceptual simplicity, writing a bug-free implementation proved notoriously subtle: Donald Knuth noted in *The Art of Computer Programming*, Volume 3 (*Sorting and Searching*, 1973) that although the first binary search was published in 1946, the first bug-free binary search did not appear in print until 1962. Even the midpoint calculation `(lo + hi) / 2` suffered from integer overflow bugs in production libraries for decades until replaced by `lo + (hi - lo) / 2`.

This formalization verifies total correctness (soundness, completeness, and termination) as well as exact logarithmic query complexity in pure Lean 4 using the overflow-safe midpoint formula `lo + (hi - lo) / 2`.

## Theorem Statement

Let $f : \mathbb{N} \to \mathbb{N}$ be a function, $t \in \mathbb{N}$ a target value, and $[\ell, r)$ a half-open index interval with $\ell, r \in \mathbb{N}$. Say that $f$ is **monotone on $[\ell, r)$** if for all $\ell \le i \le j < r$, we have $f(i) \le f(j)$.

Define `binarySearch f t lo hi` recursively by:
- If $\ell \ge r$, return $(\text{none}, 0)$.
- Otherwise, let $m = \ell + \lfloor (r - \ell) / 2 \rfloor$ and probe $f(m)$:
  - If $f(m) = t$, return $(\text{some } m, 1)$.
  - If $f(m) < t$, recurse on $[m + 1, r)$ and increment the probe counter by $1$.
  - If $f(m) > t$, recurse on $[\ell, m)$ and increment the probe counter by $1$.

Then:
1. **Soundness**: If `binarySearch f t lo hi` returns `some idx`, then $\ell \le \text{idx} < r$ and $f(\text{idx}) = t$ (regardless of monotonicity).
2. **Completeness**: If $f$ is monotone on $[\ell, r)$ and there exists $i \in [\ell, r)$ with $f(i) = t$, then `binarySearch f t lo hi` returns `some idx` with $\ell \le \text{idx} < r$ and $f(\text{idx}) = t$.
3. **Failure Characterization**: If $f$ is monotone on $[\ell, r)$, then `binarySearch f t lo hi` returns `none` if and only if $f(i) \ne t$ for all $i \in [\ell, r)$.
4. **Logarithmic Query Complexity**: Whenever $\ell < r$, the number of probes $s$ satisfies
   $$2^s \le 2(r - \ell) \qquad \text{and} \qquad s \le \lfloor \log_2(r - \ell) \rfloor + 1.$$

## Proof Overview

- **Termination**: The interval width $n = r - \ell$ strictly decreases on every recursive call because for $\ell < r$, $m = \ell + \lfloor n/2 \rfloor$ satisfies $\ell \le m < r$, whence both $m - \ell = \lfloor n/2 \rfloor < n$ and $r - (m + 1) = n - \lfloor n/2 \rfloor - 1 < n$.
- **Soundness**: By strong induction on $r - \ell$. At each step, either $f(m) = t$ with $\ell \le m < r$, or the result comes from a subinterval $[m+1, r) \subseteq [\ell, r)$ or $[\ell, m) \subseteq [\ell, r)$.
- **Completeness**: By strong induction on $r - \ell$. Given $i \in [\ell, r)$ with $f(i) = t$:
  - If $f(m) = t$, we immediately return `some m`.
  - If $f(m) < t$, monotonicity excludes $i \le m$ (which would imply $t = f(i) \le f(m) < t$), so $i \in [m+1, r)$ and the induction hypothesis applies to $[m+1, r)$.
  - If $f(m) > t$, monotonicity excludes $i \ge m$, so $i \in [\ell, m)$ and the induction hypothesis applies to $[\ell, m)$.
- **Query Complexity**: Both subintervals have width at most $\lfloor n/2 \rfloor$: trivially $m - \ell = \lfloor n/2 \rfloor$, and $r - (m + 1) = n - \lfloor n/2 \rfloor - 1 \le \lfloor n/2 \rfloor$ for all $n \ge 1$. By strong induction on $n = r - \ell$:
  - If the subinterval is non-empty (width $n' \le \lfloor n/2 \rfloor$), the induction hypothesis gives $2^{s'} \le 2 n' \le 2 \lfloor n/2 \rfloor \le n$, so $2^{s'+1} = 2 \cdot 2^{s'} \le 2n$. Similarly, $s' \le \log_2(n') + 1 \le \log_2(\lfloor n/2 \rfloor) + 1 = \log_2(n)$, so $s' + 1 \le \log_2(n) + 1$.
  - If the subinterval is empty, $s' = 0$, so $s = 1$ and both bounds hold immediately.

## Lean 4 Formalization Mapping

| Mathematical Concept / Result | Lean 4 Declaration (`Algorithms.BinarySearch`) |
|---|---|
| Monotonicity on $[\ell, r)$ | `MonotoneOn` |
| Floor base-2 logarithm $\lfloor \log_2 n \rfloor$ | `log2`, `log2_mono` |
| Binary search with probe counter | `binarySearch` |
| Soundness of returned index | `binarySearch_sound` |
| Completeness on monotone intervals | `binarySearch_complete` |
| Exact characterization of `none` | `binarySearch_none_iff` |
| Exponential probe bound $2^s \le 2(r - \ell)$ | `binarySearch_steps_exp_bound` |
| Logarithmic probe bound $s \le \lfloor \log_2(r - \ell) \rfloor + 1$ | `binarySearch_steps_le_log2` |
