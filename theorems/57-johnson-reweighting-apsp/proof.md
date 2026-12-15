# Theorem 57: Johnson's All-Pairs Shortest Paths — Potential Reweighting Invariance

## Historical Context

Dijkstra's algorithm solves single-source shortest paths in $O((V + E)\log V)$ time on graphs with non-negative edge weights, whereas sparse graphs with negative edge weights (and no negative cycles) traditionally required $O(VE)$ Bellman–Ford per source or $O(V^3)$ Floyd–Warshall. **Donald B. Johnson** (1977, *"Efficient algorithms for shortest paths in sparse networks"*, *J. ACM* 24(1):1–13) introduced **potential reweighting**: run Bellman–Ford once from an auxiliary super-source to compute vertex potentials $h(v)$, reweight every edge by $w'(u, v) = w(u, v) + h(u) - h(v)$ so that all weights become non-negative without altering shortest paths, and then run Dijkstra's algorithm from every vertex in total time $O(V^2 \log V + VE)$.

---

## Theorem Statement

Let $G = (\mathrm{Fin}\ n, \mathrm{adj}, w)$ be a weighted directed graph with integer edge weights $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{Z}$, and let $h : \mathrm{Fin}\ n \to \mathbb{Z}$ be any vertex potential function. Define the reweighted graph `reweight G h` with the same edges and weights
$$w'(u, v) = w(u, v) + h(u) - h(v).$$

1. **Telescoping Walk-Weight Identity (`walkWeight_reweight`):** For every directed walk $p$ from $u$ to $v$,
   $$\mathrm{walkWeight}(w', p) = \mathrm{walkWeight}(w, p) + h(u) - h(v).$$
   In particular, every closed walk $c$ has invariant weight (`cycle_weight_invariant`): $\mathrm{walkWeight}(w', c) = \mathrm{walkWeight}(w, c)$.
2. **Shortest-Path Preservation (`isShortestWalk_reweight_iff`):** A walk $p$ from $u$ to $v$ is a minimum-weight $u$-$v$ walk under $w$ if and only if it is a minimum-weight $u$-$v$ walk under $w'$.
3. **Non-Negativity from Triangle-Inequality Potentials (`reweight_nonneg_of_potential`, `reweight_nonneg_iff_potential`):** Whenever $h$ satisfies $h(v) \le h(u) + w(u, v)$ for every edge $(u, v)$ (as produced by Bellman–Ford from a super-source), $w'(u, v) \ge 0$ for every edge $(u, v)$—and conversely. As a corollary (`no_neg_cycle_of_potential`), any graph admitting a valid potential has no negative-weight cycle.

---

## Proof Overview

- **Telescoping Sum:** Structural induction on the walk $p$ cancels every intermediate potential term $-h(v) + h(v) = 0$, leaving only the endpoint shift $+h(u) - h(v)$.
- **Shortest-Path Invariance:** Since all $u$-$v$ walks shift by the exact same constant $h(u) - h(v)$, the inequality $\mathrm{walkWeight}(w, p) \le \mathrm{walkWeight}(w, q)$ is equivalent to $\mathrm{walkWeight}(w', p) \le \mathrm{walkWeight}(w', q)$.
- **Non-Negativity & Cycle Soundness:** The triangle inequality $h(v) \le h(u) + w(u, v)$ rearranges directly to $0 \le w(u, v) + h(u) - h(v) = w'(u, v)$. Since every closed walk has invariant weight and is a sum of non-negative reweighted edges, no negative-weight cycle can exist.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Weighted directed graph & reweighting | `Algorithms.JohnsonReweightingAPSP.WDiGraph`, `reweight` |
| Telescoping Walk-Weight Identity | `Algorithms.JohnsonReweightingAPSP.walkWeight_reweight` |
| Cycle-Weight Invariance | `Algorithms.JohnsonReweightingAPSP.cycle_weight_invariant` |
| Shortest-Path Preservation | `Algorithms.JohnsonReweightingAPSP.isShortestWalk_reweight_iff` |
| Non-Negativity from Valid Potential | `Algorithms.JohnsonReweightingAPSP.reweight_nonneg_of_potential` |
| Non-Negativity Equivalence | `Algorithms.JohnsonReweightingAPSP.reweight_nonneg_iff_potential` |
| No Negative Cycles from Valid Potential | `Algorithms.JohnsonReweightingAPSP.no_neg_cycle_of_potential` |
