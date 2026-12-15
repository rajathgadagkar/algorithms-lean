# Metric TSP 2-Approximation via MST Doubling & Shortcutting

## Historical Context

The **Traveling Salesman Problem (TSP)** asks for a minimum-weight Hamiltonian cycle visiting all $n$ vertices of a complete weighted graph. While general TSP cannot be approximated within any computable factor unless $\mathsf{P} = \mathsf{NP}$, restricting distances to satisfy the **metric axioms** (zero self-distance, symmetry, and the triangle inequality) makes constant-factor approximation possible. In 1977, Rosenkrantz, Stearns, and Lewis introduced the classic **double-tree (MST doubling & shortcutting)** algorithm, showing that duplicating a Minimum Spanning Tree, taking an Eulerian tour, and shortcutting repeated vertices produces a Hamiltonian tour of weight at most $2 \cdot \mathrm{OPT}$.

## Theorem Statement

Let $(V, d)$ be a finite metric space on $V = \mathrm{Fin}\,n$ (`MetricSpace n`) satisfying $d(u, u) = 0$, $d(u, v) = d(v, u)$, and $d(u, w) \le d(u, v) + d(v, w)$. For a walk $w$, `walkWeight M w` sums consecutive edge distances; for a non-empty tour $t = u :: \mathrm{rest}$, `tourWeight M t = walkWeight M (t ++ [u])` adds the closing edge back to $u$. A rooted spanning tree $T$ (`RTree n`, `IsSpanningTree T`) is a Minimum Spanning Tree (`IsMST M T`) if its total edge weight `treeWeight M T` is at most that of every spanning tree.

Given an MST $T$, the algorithm `tspApprox T := shortcut (eulerTour T)` computes the Eulerian DFS traversal `eulerTour T` and removes all repeated vertex occurrences while preserving first-visit order.

**Theorem (Metric TSP 2-Approximation).** For any finite metric space `M`, any MST `T` (`IsMST M T`), and any Hamiltonian tour `optTour` (`IsHamiltonianTour optTour`):
1. *(MST Lower Bound)* $\mathrm{treeWeight}(T) \le \mathrm{tourWeight}(\mathrm{optTour})$.
2. *(Tree Doubling Bound)* $\mathrm{walkWeight}(\mathrm{eulerTour}(T)) = 2 \cdot \mathrm{treeWeight}(T)$.
3. *(Triangle-Inequality Shortcutting)* $\mathrm{tourWeight}(\mathrm{shortcut}(w)) \le \mathrm{walkWeight}(w)$ for any non-empty closed walk $w$.
4. *(2-Approximation Guarantee)* `tspApprox T` is a valid Hamiltonian tour and
   $$\mathrm{tourWeight}(\mathrm{tspApprox}(T)) \le 2 \cdot \mathrm{tourWeight}(\mathrm{optTour}).$$

## Proof Overview

1. **MST Lower Bound (`mst_lower_bound`):** Deleting the closing edge of `optTour` produces a Hamiltonian path, encoded as a path-shaped rooted tree `pathToTree optTour hne`. Its vertex list equals `optTour` (`pathToTree_vertices`), so it is a spanning tree, and its tree weight equals `walkWeight M optTour` (`pathToTree_weight`). Since `tourWeight M optTour = walkWeight M optTour + d(last, head)`, MST minimality yields $\mathrm{treeWeight}(T) \le \mathrm{walkWeight}(\mathrm{optTour}) \le \mathrm{tourWeight}(\mathrm{optTour})$.
2. **Tree Doubling Bound (`eulerTour_weight`):** By well-founded induction on `sizeOf T`, `eulerTour T` begins and ends at `T.root` (`eulerTour_head`, `eulerTour_last`), traverses every edge $(r, c.\mathrm{root})$ once downward and once upward, and visits each child subtree via its own Eulerian tour. Using symmetry $d(c.\mathrm{root}, r) = d(r, c.\mathrm{root})$ and `walkWeight_append`, we obtain $\mathrm{walkWeight}(\mathrm{eulerTour}(T)) = 2 \cdot \mathrm{treeWeight}(T)$.
3. **Triangle-Inequality Shortcutting (`shortcut_tourWeight_le`):** By induction on `List.Sublist`, skipping any intermediate vertex cannot increase walk weight (`walkWeight_skip`, `walkWeight_sublist_le`). Because `shortcut w` is a sublist of `w` (`shortcut_sublist`) starting at `w.head`, appending `r = w.head` yields a sublist of `w ++ [r]`. Since `w` is closed (`w.getLast = r`), `walkWeight M (w ++ [r]) = walkWeight M w + d(r, r) = walkWeight M w`, establishing `tourWeight M (shortcut w) ≤ walkWeight M w`.
4. **Combining the Bounds (`metric_tsp_2_approx`):** `shortcut` preserves membership (`shortcut_mem_iff`) and removes duplicates (`shortcut_nodup`), while `eulerTour T` visits exactly `treeVertices T` (`eulerTour_mem_iff`), so `tspApprox T` is a valid Hamiltonian tour (`tspApprox_hamiltonian`). Chaining the three inequalities yields $\mathrm{tourWeight}(\mathrm{tspApprox}(T)) \le 2 \cdot \mathrm{tourWeight}(\mathrm{optTour})$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.MetricTSP`) |
|---|---|
| Finite metric space on `Fin n` | `MetricSpace` |
| Walk and closed tour weights | `walkWeight`, `tourWeight` |
| Hamiltonian tour predicate | `IsHamiltonianTour` |
| Rooted tree, vertices, and weight | `RTree`, `treeVertices`, `treeWeight` |
| Spanning tree and MST predicates | `IsSpanningTree`, `IsMST` |
| Hamiltonian path to spanning tree | `pathToTree`, `pathToTree_vertices`, `pathToTree_weight` |
| Eulerian DFS traversal | `eulerTour`, `eulerTour_head`, `eulerTour_last`, `eulerTour_mem_iff` |
| Vertex deduplication / shortcutting | `shortcutAux`, `shortcut`, `tspApprox` |
| (1) MST lower bound | `mst_lower_bound` |
| (2) Tree doubling exact weight | `eulerTour_weight` |
| (3) Triangle-inequality shortcutting | `walkWeight_sublist_le`, `shortcut_tourWeight_le` |
| (4) Main 2-approximation theorem | `tspApprox_hamiltonian`, `metric_tsp_2_approx` |
