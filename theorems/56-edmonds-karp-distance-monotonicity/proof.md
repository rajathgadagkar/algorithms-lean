# Theorem 56: Edmonds–Karp Algorithm — Shortest Augmenting Path Distance Monotonicity

## Historical Context

The Ford–Fulkerson method (1956) computes maximum flows by repeatedly augmenting along arbitrary $s$-$t$ paths in the residual network, which can take $\Omega(|f^*|)$ iterations for integer capacities and may fail to terminate for irrational capacities. **Yefim A. Dinitz (Dinic)** (1970, *"Algorithm for solution of a problem of maximum flow in networks with power estimation"*, *Soviet Math. Dokl.* 11:1277–1280) and **Jack Edmonds & Richard M. Karp** (1972, *"Theoretical improvements in algorithmic efficiency for network flow problems"*, *J. ACM* 19(2):248–264) independently proved that always augmenting along a **shortest** (fewest-edges) $s$-$t$ path in the residual graph guarantees strongly polynomial termination in $O(VE)$ augmentations and $O(VE^2)$ time. The entire complexity bound rests on two structural invariants: shortest-path distances from $s$ never decrease, and every time a critical (saturated) edge $(u, v)$ reappears in the residual graph, the distance $d(s, u)$ increases by at least $2$.

---

## Theorem Statement

Let $G = (V, E)$ be a residual directed graph on $V = \mathrm{Fin}\ n$ with source $s \in V$, and let $\mathrm{IsDist}\ G\ s\ v\ d$ denote that the unweighted shortest-path distance from $s$ to $v$ in $G$ is $d$. A residual-graph transition $G \to G'$ is a **shortest-path augmentation step** (`IsShortestAugStep G G' s`) if every newly created edge $(v, u) \in E' \setminus E$ is the reverse of an edge $(u, v) \in E$ lying on a shortest path from $s$ in $G$, i.e., $d_G(s, v) = d_G(s, u) + 1$.

1. **Distance Monotonicity (`distance_monotonicity`, `distance_monotonicity_exists`, `distance_monotonicity_seq`):**
   Across any single shortest-path augmentation step $G \to G'$ (and by induction across any finite sequence $G \to^* G'$), if $v$ is reachable from $s$ in $G'$ with distance $d'$, then $v$ was already reachable from $s$ in $G$ with distance $d \le d'$.
2. **Critical Edge Distance Jump (`critical_edge_distance_jump`, `critical_edge_jump_seq`):**
   Suppose edge $(u, v)$ lies on a shortest path from $s$ in $G$ ($d_G(s, v) = d_G(s, u) + 1$), disappears after being saturated, and after a sequence of shortest-path augmentations reaching $G_1$ with $(u, v) \notin E(G_1)$, reappears in the next shortest-path augmentation step $G_1 \to G_2$ (so $(u, v) \in E(G_2)$). Then:
   - $d_{G_1}(s, u) \ge d_G(s, u) + 2$, and
   - if $u$ is reachable in $G_2$ (or any subsequent $G'$), $d_{G_2}(s, u) \ge d_G(s, u) + 2$.

---

## Proof Overview

- **Walk-Level Monotonicity (`walk_dist_mono`):** By direct structural induction on any walk of length $k$ from $s$ to $v$ in $G'$, we prove $\exists d,\ \mathrm{IsDist}\ G\ s\ v\ d \land d \le k$. At the final edge $(u, v)$ of the walk, the inductive hypothesis gives $d_G(s, u) \le k$:
  - If $(u, v) \in E(G)$, extending the shortest $s$-$u$ walk in $G$ by $(u, v)$ gives a walk of length $d_G(s, u) + 1 \le k + 1$, so $d_G(s, v) \le k + 1$.
  - If $(u, v) \notin E(G)$, the shortest-path augmentation hypothesis gives $d_G(s, u) = d_G(s, v) + 1$, hence $d_G(s, v) < d_G(s, u) \le k < k + 1$.
- **Critical Edge Jump:** For $(u, v) \notin E(G_1)$ to reappear in $G_2$, the reverse edge $(v, u)$ must lie on a shortest path in $G_1$, so $d_{G_1}(s, u) = d_{G_1}(s, v) + 1$. By multi-step monotonicity from $G$ to $G_1$, $d_{G_1}(s, v) \ge d_G(s, v) = d_G(s, u) + 1$, yielding $d_{G_1}(s, u) \ge d_G(s, u) + 2$, which persists to $G_2$ and all subsequent residual graphs by monotonicity.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Unweighted shortest-path distance | `Algorithms.EdmondsKarpDistanceMonotonicity.IsDist` |
| Shortest-path augmentation step | `Algorithms.EdmondsKarpDistanceMonotonicity.IsShortestAugStep` |
| Multi-step augmentation sequence | `Algorithms.EdmondsKarpDistanceMonotonicity.IsShortestAugSeq` |
| Distance Monotonicity (existence form) | `Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity_exists` |
| Distance Monotonicity (explicit distances) | `Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity` |
| Multi-Step Distance Monotonicity | `Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity_seq` |
| Critical Edge Distance Jump ($\ge +2$) | `Algorithms.EdmondsKarpDistanceMonotonicity.critical_edge_distance_jump` |
| Re-Criticality Jump Across Sequences | `Algorithms.EdmondsKarpDistanceMonotonicity.critical_edge_jump_seq` |
