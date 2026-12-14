# Dijkstra's Algorithm: Non-Negative Shortest-Path Optimality

## Historical Context

In 1959, Edsger W. Dijkstra published *"A Note on Two Problems in Connexion with Graphs"* in *Numerische Mathematik*, presenting his greedy single-source shortest-path algorithm for directed graphs with non-negative edge weights. By maintaining a growing set of settled vertices whose shortest-path distances from a source $s$ are finalized and repeatedly settling the unsettled vertex of minimum tentative distance, Dijkstra's algorithm avoids revisiting settled vertices and achieves optimal performance across network routing, navigation, and combinatorial optimization.

## Theorem Statement

Let $G = (V, w)$ be a weighted directed graph on $V = \{0, \dots, n - 1\}$ (`Fin n`) with partial non-negative edge weights $w : V \times V \to \mathbb{N} \cup \{\infty\}$ (`Option Nat`), and fix a source vertex $s \in V$.

- A directed walk $s = v_0 \to v_1 \to \dots \to v_k = v$ has weight $\sum_{i=0}^{k-1} w(v_i, v_{i+1}) \in \mathbb{N}$.
- `IsShortestDist G s v d` holds iff there is a walk from $s$ to $v$ of weight $d$ and every walk from $s$ to $v$ has weight $\ge d$.
- `dijkstraRun G s k` executes $k$ iterations of Dijkstra's greedy settling loop starting from `settled = ∅`, `dist(s) = some 0`, `dist(v) = none` ($v \neq s$).

**Theorem (Dijkstra 1959).**
1. **Settled-Set Invariant (`dijkstra_invariant_preserved`):** For every $k \ge 0$, every settled vertex $v$ in `dijkstraRun G s k` satisfies `dist(v) = some d` with `IsShortestDist G s v d`; every finite tentative distance is witnessed by a walk from $s$; and every outgoing edge from a settled vertex has been relaxed.
2. **Total Optimality (`dijkstra_total_optimality`):** After $n$ iterations (`st = dijkstraRun G s n`), for every vertex $v \in V$:
   - `st.dist v = some d` $\iff$ `IsShortestDist G s v d`, and
   - `st.dist v = none` $\iff$ $v$ is unreachable from $s$.

## Proof Overview

1. **First-Unsettled Crossing Lemma (`walk_first_unsettled`):**
   Given any walk from a settled vertex $s$ to an unsettled vertex $v$ of total weight $d$, induction on the walk locates an edge $x \to y$ along the walk with $x$ settled, $y$ unsettled, and prefix weight $d_x + w(x, y) \le d$. This step critically uses non-negativity ($w \in \mathbb{N}$), ensuring suffix weights cannot decrease total weight.

2. **Greedy Settling Optimality (`greedy_settle_optimal`):**
   Let $u$ be an unsettled vertex minimizing `st.dist u = some d_u`. Consider any walk from $s$ to $u$ of weight $d'$.
   - If $s$ is unsettled, then $d_u \le \mathrm{dist}(s) \le 0 \le d'$.
   - If $s$ is settled, the crossing lemma yields $x \to y$ with $x$ settled, $y$ unsettled, and $d_x + w(x, y) \le d'$. By the settled-set invariant, $\mathrm{dist}(x) = d_x^* \le d_x$; by the frontier relaxation invariant, $\mathrm{dist}(y) \le d_x^* + w(x, y)$; and by greedy minimality of $u$, $d_u \le \mathrm{dist}(y) \le d'$.
   Thus $d_u$ is the exact shortest-path distance to $u$.

3. **Invariant Preservation (`dijkstraInv_step`):**
   Settling $u$ and relaxing its outgoing edges preserves all four invariant clauses: new tentative distances are realized by extending $u$'s walk; already-optimal distances (including $u$ and all previously settled vertices) cannot strictly decrease (`relax_preserves_optimal`); and all edges out of $u$ become relaxed.

4. **Termination & Total Optimality (`dijkstra_terminated_after_n`, `dijkstra_total_optimality`):**
   Each active step strictly increases `settledCount ≤ n`, so after $n$ iterations `findMinUnsettled = none` (every unsettled vertex has `dist = none`). Any reachable vertex $v$ must therefore be settled (otherwise `walk_first_unsettled` would produce an unsettled frontier vertex $y$ with finite `dist y`), giving its exact shortest-path distance; any unreachable vertex cannot have a finite `dist` by soundness.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Weighted directed graph (`Option Nat`) | `Algorithms.DijkstraShortestPaths.WDiGraph` |
| Directed walk with `Nat` weight | `Algorithms.DijkstraShortestPaths.Walk` |
| Shortest-path distance / Unreachability | `IsShortestDist`, `Unreachable` |
| Algorithm state & $k$-step execution | `DijkstraState`, `dijkstraStep`, `dijkstraRun` |
| First-unsettled walk crossing lemma | `Algorithms.DijkstraShortestPaths.walk_first_unsettled` |
| Loop invariant & preservation | `DijkstraInv`, `dijkstra_invariant_preserved` |
| Greedy settling optimality | `Algorithms.DijkstraShortestPaths.greedy_settle_optimal` |
| Reachable optimality after $n$ steps | `Algorithms.DijkstraShortestPaths.dijkstra_optimal_reachable` |
| Unreachable `none` characterization | `Algorithms.DijkstraShortestPaths.dijkstra_unreachable_none` |
| Total optimality iff characterization | `Algorithms.DijkstraShortestPaths.dijkstra_total_optimality` |
