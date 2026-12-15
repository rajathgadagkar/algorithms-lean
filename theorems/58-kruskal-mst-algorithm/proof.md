# Theorem 58: Kruskal's MST Algorithm — End-to-End Correctness & Optimality

## Historical Context

The minimum spanning tree (MST) problem asks for a minimum-weight acyclic subgraph connecting all vertices of a weighted undirected graph. After Otakar Borůvka's (1926) parallel component-merging algorithm, **Joseph B. Kruskal** (1956, *"On the shortest spanning subtree of a graph and the traveling salesman problem"*, *Proc. Amer. Math. Soc.* 7(1):48–50) gave the classic greedy edge-sorting algorithm: sort all edges in non-decreasing order of weight and scan them sequentially, adding each edge $e = (u, v)$ to the growing forest if and only if $u$ and $v$ are not already connected. Kruskal's algorithm is one of the canonical examples of matroid greedy optimality (graphic matroids) and runs in $O(E \log V)$ time with Union-Find.

---

## Theorem Statement

Let $G : \mathrm{List}\ (\mathrm{Edge}\ n)$ be a weighted undirected graph on $\mathrm{Fin}\ n$ with integer edge weights, let `sortEdges G` sort $G$ in non-decreasing weight order, and let `kruskal G` scan `sortEdges G` from an empty forest, including each edge $e$ if and only if $\neg \mathrm{Reach}\ F\ e.u\ e.v$.

1. **Forest and Exact Reachability Preservation (`kruskal_isForest`, `kruskal_reach_iff`):**
   - `kruskal G` is a subgraph of $G$ (`kruskal_subset`) and is always an acyclic forest (`IsForest (kruskal G)`).
   - For all $a, b \in \mathrm{Fin}\ n$, $\mathrm{Reach}\ (\mathrm{kruskal}\ G)\ a\ b \iff \mathrm{Reach}\ G\ a\ b$.
   - In particular, if $G$ is connected, `kruskal G` is a spanning tree of $G$ (`kruskal_isSpanningTree`).
2. **Global MST Optimality (`kruskal_optimal`):**
   If $G$ is connected, then for **every** spanning tree $T$ of $G$,
   $$\mathrm{totalWeight}(\mathrm{kruskal}\ G) \le \mathrm{totalWeight}(T).$$

---

## Proof Overview

- **Single-Edge Reachability Decomposition (`reach_cons_iff`):** Adding a single edge $e$ to an edge list $L$ connects $x$ and $y$ iff they were already connected in $L$, or $e$ bridges $x$'s component to $y$'s component. This immediately yields that removing any edge from a forest leaves a forest and disconnects its endpoints (`IsForest.split_disconnects`).
- **Forest Cut-Exchange Existence (`forest_cut_edge_exists`) & Spanning Tree Exchange (`spanningTree_exchange`):** For any forest $T$, connected endpoints $x, y$, and cut $S$ separating $x$ from $y$, structural induction on `IsForest T` locates an edge $f \in T$ that both crosses $S$ and disconnects $x$ from $y$ in $T \setminus \{f\}$. Swapping $f$ out for $e$ yields a spanning tree $T'$ with $\mathrm{totalWeight}(T') + f.w = \mathrm{totalWeight}(T) + e.w$.
- **Greedy Safe-Extension Invariant (`kruskalLoop_extends_optimal`):** By induction on the remaining sorted edges `rest`, any spanning tree $T \supseteq F$ can be transformed without increasing total weight into a spanning tree $T^* \supseteq \mathrm{kruskalLoop}\ \mathrm{rest}\ F$: whenever Kruskal adds $e \notin T$, the cut $S(v) \equiv \mathrm{Reach}\ F\ e.u\ v$ separates $e.u$ from $e.v$, forcing the cut-crossing tree edge $f \in T$ to lie in `rest` with $e.w \le f.w$, so exchanging $f$ for $e$ preserves or lowers weight. Since `kruskal G` is already a spanning tree contained in the forest $T^*$, they have the exact same edge set (`spanningTree_subset_forest_eq`) and equal total weight.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Forest cut-exchange edge existence | `Algorithms.KruskalMSTAlgorithm.forest_cut_edge_exists` |
| Spanning tree edge exchange lemma | `Algorithms.KruskalMSTAlgorithm.spanningTree_exchange` |
| Kruskal's algorithm (`sortEdges` + `kruskalLoop`) | `Algorithms.KruskalMSTAlgorithm.kruskal` |
| Forest invariant | `Algorithms.KruskalMSTAlgorithm.kruskal_isForest` |
| Exact reachability preservation | `Algorithms.KruskalMSTAlgorithm.kruskal_reach_iff` |
| Spanning tree correctness (connected $G$) | `Algorithms.KruskalMSTAlgorithm.kruskal_isSpanningTree` |
| Global MST Optimality | `Algorithms.KruskalMSTAlgorithm.kruskal_optimal` |
