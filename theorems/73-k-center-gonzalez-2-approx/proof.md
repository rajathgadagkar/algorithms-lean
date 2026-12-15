# Metric $k$-Center 2-Approximation (Gonzalez Farthest-First Traversal)

## Historical Context

The **Metric $k$-Center** problem asks to select at most $k$ centers from a finite metric space $(V, d)$ so as to minimize the maximum distance from any point to its nearest chosen center (the covering radius). In 1985, Teofilo F. Gonzalez introduced the **farthest-first traversal** greedy algorithm: start with an arbitrary center $c_0$, and repeatedly add the point maximizing its distance to the current center set until $k$ centers are chosen. Gonzalez proved that this $O(nk)$ algorithm achieves a 2-approximation to the optimal covering radius, which is best possible unless $\mathsf{P} = \mathsf{NP}$ (Hsu–Nemhauser 1979).

## Theorem Statement

Let $(V, d)$ be a finite metric space on $V = \mathrm{Fin}\,n$ with $n > 0$ (`MetricSpace n`). For a non-empty list of centers $C : \mathrm{List}\,(\mathrm{Fin}\,n)$:
- `distToSet M v C` $= \min_{c \in C} d(v, c)$;
- `farthestPoint M hn C` $\in \mathrm{Fin}\,n$ maximizes `distToSet M v C`;
- `radius M hn C` $= \max_{v \in \mathrm{Fin}\,n} \min_{c \in C} d(v, c)$.

For $k \ge 1$ and an arbitrary initial center $c_0$, `gonzalez M hn c₀ k` produces $k$ centers by iteratively prepending `farthestPoint M hn C` for $k - 1$ steps.

**Theorem (Gonzalez $k$-Center 2-Approximation).** For any finite metric space `M` on `Fin n` ($n > 0$), any $k \ge 1$, and any initial center $c_0$:
1. *(Separation Invariant)* Letting $C = \mathrm{gonzalez}(M, c_0, k)$ and $u = \mathrm{farthestPoint}(M, C)$, the $k + 1$ points $u :: C$ are pairwise separated by at least $\mathrm{radius}(M, C)$ (`PairwiseSep M (radius M hn C) (u :: C)`).
2. *(2-Approximation Guarantee)* For every non-empty center set $\mathrm{OPT}$ of size $|\mathrm{OPT}| \le k$,
   $$\mathrm{radius}(M, \mathrm{gonzalez}(M, c_0, k)) \le 2 \cdot \mathrm{radius}(M, \mathrm{OPT}).$$

## Proof Overview

1. **Monotonicity of Covering Radius (`distToSet_mono`, `radius_mono`):** Adding centers to a non-empty set $C$ can only decrease (or preserve) each point's nearest-center distance, and hence $\mathrm{radius}(M, u :: C) \le \mathrm{radius}(M, C)$.
2. **Separation Invariant (`gonzalezAux_sep`, `gonzalez_separation_invariant`):** By induction on the number of greedy steps, the center list $C_t$ always satisfies `PairwiseSep M (radius M hn C_t) C_t`. When the next farthest point $u$ is added, $d(u, c) \ge \mathrm{distToSet}(u, C_t) = \mathrm{radius}(C_t)$ for every $c \in C_t$, so $u :: C_t$ is pairwise separated by $\mathrm{radius}(C_t) \ge \mathrm{radius}(u :: C_t)$. Appending one final farthest point $u^*$ after $k$ centers yields $k + 1$ points in $L = u^* :: C$ pairwise separated by at least $\mathrm{radius}(C)$.
3. **Finite Pigeonhole Principle (`pigeonhole_fin`):** By induction on the codomain size $b$, any function $f : \mathrm{Fin}\,a \to \mathrm{Fin}\,b$ with $b < a$ has two distinct indices $i < j$ with $f(i) = f(j)$.
4. **Triangle-Inequality 2-Approximation (`gonzalez_2_approx`):** Map each of the $k + 1$ positions in $L = u^* :: C$ to its closest center index in $\mathrm{OPT}$ (`closestCenterIdx`). Since $|\mathrm{OPT}| \le k < k + 1 = |L|$, `pigeonhole_fin` yields indices $i < j$ whose points $p = L[i]$ and $q = L[j]$ share a common closest center $c \in \mathrm{OPT}$. By separation, triangle inequality, and symmetry:
   $$\mathrm{radius}(C) \le d(p, q) \le d(p, c) + d(c, q) = \mathrm{distToSet}(p, \mathrm{OPT}) + \mathrm{distToSet}(q, \mathrm{OPT}) \le 2 \cdot \mathrm{radius}(\mathrm{OPT}).$$

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.KCenterGonzalez`) |
|---|---|
| Finite metric space on `Fin n` | `MetricSpace` |
| Distance to center set and closest center index | `distToSet`, `closestCenterIdx`, `closestCenterIdx_spec` |
| Farthest point and covering radius | `argmaxList`, `farthestPoint`, `radius` |
| Monotonicity of distance and radius | `distToSet_mono`, `radius_mono` |
| Gonzalez farthest-first algorithm | `gonzalezAux`, `gonzalez`, `gonzalez_length` |
| Pairwise separation predicate | `PairwiseSep`, `pairwiseSep_getElem` |
| (1) Separation invariant | `gonzalezAux_sep`, `gonzalez_separation_invariant` |
| Finite Pigeonhole Principle on `Fin` | `pigeonhole_fin` |
| (2) Main 2-approximation theorem | `gonzalez_2_approx` |
