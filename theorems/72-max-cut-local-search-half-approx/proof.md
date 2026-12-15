# Max-Cut 1/2-Approximation via Local-Search Flip

## Historical Context

The **Maximum Cut (Max-Cut)** problem asks to partition the vertices of an undirected graph $G = (V, E)$ into two disjoint sets so as to maximize the number of edges crossing the partition. Max-Cut was among Karp's original 21 NP-complete problems (1972). In 1976, Sahni and Gonzalez showed that the simplest possible **1-flip local search** heuristic—repeatedly moving any vertex to the opposite side whenever doing so strictly increases the number of cut edges—terminates at a locally optimal cut containing at least half of all edges, yielding a $1/2$-approximation to the global optimum.

## Theorem Statement

Let $G = (V, E)$ be a finite simple undirected graph on $V = \mathrm{Fin}\,n$ (`SimpleGraph n`, symmetric and loopless adjacency predicate `adj`). A cut is a function $S : \mathrm{Fin}\,n \to \mathrm{Bool}$ (`Cut n`). Define:
- `edgeCount G` $= |E|$ (count of undirected edges $\{u, v\}$ with $u < v$);
- `cutSize G S` $= |E(S, \bar{S})|$ (count of edges with $S(u) \ne S(v)$);
- `flipVertex S v`, which toggles only vertex $v$;
- `IsLocallyOptimal G S`: $\forall v,\ \mathrm{cutSize}(G, \mathrm{flipVertex}(S, v)) \le \mathrm{cutSize}(G, S)$.

The greedy 1-flip algorithm `localSearchMaxCut G S₀` scans `Fin n` for a vertex `v` whose flip strictly increases `cutSize` (`findImprovingVertex`), flips it, and repeats until no improving flip exists.

**Theorem (Max-Cut 1/2-Approximation).** For any simple graph `G` and any initial cut `S₀`, `localSearchMaxCut G S₀` terminates at a cut $S$ such that:
1. *(Local Optimality)* `IsLocallyOptimal G S` and `cutSize G S₀ ≤ cutSize G S`.
2. *(Half-of-Edges Bound)* $2 \cdot \mathrm{cutSize}(G, S) \ge \mathrm{edgeCount}(G)$.
3. *(1/2-Approximation Guarantee)* For every cut $S' : \mathrm{Fin}\,n \to \mathrm{Bool}$,
   $$2 \cdot \mathrm{cutSize}(G, S) \ge \mathrm{cutSize}(G, S').$$

## Proof Overview

1. **Handshaking Identities (`handshaking_deg`, `handshaking_cutDeg`):** For any symmetric loopless boolean relation $P$ on $\mathrm{Fin}\,n$, summing $P(u, v)$ over all ordered pairs $(u, v)$ equals twice the sum over unordered pairs $u < v$ (`sumFin_symm_pairs`). Instantiating $P$ with adjacency and cut-adjacency yields $\sum_u \deg(u) = 2|E|$ and $\sum_u \mathrm{cutDeg}_S(u) = 2\,\mathrm{cutSize}(G, S)$.
2. **Single-Vertex Flip Gain (`cutSize_flip`):** Flipping vertex $v$ turns its incident cut edges into same-side edges and vice versa while leaving all non-incident edges unchanged, giving the exact identity
   $$\mathrm{cutSize}(G, \mathrm{flipVertex}(S, v)) + \mathrm{cutDeg}_S(v) = \mathrm{cutSize}(G, S) + \mathrm{sameDeg}_S(v).$$
3. **Termination & Local Optimality (`localSearchMaxCut`, `localSearchMaxCut_locally_optimal`):** Every cut satisfies `cutSize G S ≤ edgeCount G` (`cutSize_le_edgeCount`). Each recursive call strictly increases `cutSize G S`, so the potential `edgeCount G - cutSize G S` strictly decreases, proving termination by well-founded induction. When `findImprovingVertex G S = none`, `findImprovingIn_none` establishes `IsLocallyOptimal G S`.
4. **Degree Bound & 1/2-Approximation (`locally_optimal_deg_bound`, `locally_optimal_half_edges`, `max_cut_local_search_half_approx`):** At a locally optimal cut $S$, `cutSize_flip` implies $\mathrm{sameDeg}_S(v) \le \mathrm{cutDeg}_S(v)$ for every $v$, so $\deg(v) = \mathrm{cutDeg}_S(v) + \mathrm{sameDeg}_S(v) \le 2\,\mathrm{cutDeg}_S(v)$. Summing over all $v \in \mathrm{Fin}\,n$ and applying both handshaking lemmas gives $2|E| \le 4\,\mathrm{cutSize}(G, S)$, hence $|E| \le 2\,\mathrm{cutSize}(G, S)$. Since every cut $S'$ satisfies $\mathrm{cutSize}(G, S') \le |E|$, we conclude $\mathrm{cutSize}(G, S') \le 2\,\mathrm{cutSize}(G, S)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.MaxCutLocalSearch`) |
|---|---|
| Finite simple undirected graph | `SimpleGraph` |
| Cut and single-vertex flip | `Cut`, `flipVertex` |
| Edge count and cut size | `edgeCount`, `cutSize` |
| Vertex degree, cut-degree, same-side degree | `deg`, `cutDeg`, `sameDeg` |
| Local optimality predicate | `IsLocallyOptimal` |
| General symmetric handshaking identity | `sumFin_symm_pairs`, `handshaking_deg`, `handshaking_cutDeg` |
| Exact single-flip gain formula | `cutSize_flip` |
| Greedy 1-flip local search | `findImprovingVertex`, `localSearchMaxCut` |
| (1) Termination & local optimality | `localSearchMaxCut_locally_optimal` |
| (2) Half-of-edges & 1/2-approximation | `locally_optimal_deg_bound`, `locally_optimal_half_edges`, `max_cut_local_search_half_approx` |
