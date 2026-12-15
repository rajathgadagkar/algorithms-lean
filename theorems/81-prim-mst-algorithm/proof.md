# Theorem 81: Prim's MST Algorithm — End-to-End Correctness & Optimality

## Historical Context

The minimum spanning tree (MST) problem seeks a minimum-weight connected acyclic subgraph spanning all vertices of a weighted undirected graph. First discovered by Czech mathematician **Vojtěch Jarník** (1930, *"O jistém problému minimálním"*, *Práce Moravské Přírodovědecké Společnosti* 6:57–63), and independently rediscovered by **Robert C. Prim** (1957, *"Shortest connection networks and some generalizations"*, *Bell System Technical Journal* 36(6):1389–1401) and Edsger W. Dijkstra (1959), Prim's algorithm grows a single tree $T$ from an arbitrary starting vertex $s$: at each of the $n - 1$ steps, it selects a minimum-weight edge crossing the cut $(S, V \setminus S)$ between the currently spanned vertex set $S$ and the unvisited vertices $V \setminus S$, adding that edge and its new endpoint to the tree. With a binary or Fibonacci heap, Prim's algorithm runs in $O((V + E)\log V)$ or $O(E + V \log V)$ time.

---

## Theorem Statement

Let $G : \mathrm{List}\ (\mathrm{Edge}\ n)$ be a connected weighted undirected graph on $\mathrm{Fin}\ n$ ($n > 0$) with integer edge weights, and let $\mathrm{start} : \mathrm{Fin}\ n$. Starting from the state $(S_0, E_0) = ([\mathrm{start}], [])$, let $\mathrm{primStep}\ G$ select a minimum-weight edge $e \in G$ crossing $(S, V \setminus S)$ via $\mathrm{minWeightEdge}\ (\mathrm{crossingEdges}\ G\ S)$ and update $S \leftarrow \mathrm{newV} :: S$, $E \leftarrow e :: E$. Let $\mathrm{primLoop}\ G\ k$ iterate $\mathrm{primStep}\ G$ for $k$ steps, and $\mathrm{primMST}\ G\ \mathrm{start} := (\mathrm{primLoop}\ G\ (n - 1)\ \langle[\mathrm{start}], []\rangle).\mathrm{edges}$.

1. **Tree-Growing Invariant (`primLoop_invariant`):**
   For every $k < n$, after $k$ steps the state $(S_k, E_k)$ satisfies `PrimInv G (S_k, E_k) k`:
   - $S_k$ is duplicate-free with $|S_k| = k + 1$,
   - $E_k \subseteq G$ is an acyclic forest (`IsForest E_k`) with $|E_k| = k$,
   - all endpoints of $E_k$ lie in $S_k$, and every pair of vertices in $S_k$ is mutually reachable in $E_k$.
2. **Safe-Edge Invariant (`primLoop_safe_mst`):**
   For every $k < n$ and any MST $T$ of $G$, there exists an MST $T^*$ of $G$ such that $E_k \subseteq T^*$.
3. **Spanning Tree Correctness & End-to-End MST Optimality (`primMST_isSpanningTree`, `primMST_optimal`, `primMST_isMST`):**
   After $n - 1$ steps, $\mathrm{primMST}\ G\ \mathrm{start}$ is a spanning tree of $G$, and for **every** spanning tree $T$ of $G$,
   $$\mathrm{totalWeight}(\mathrm{primMST}\ G\ \mathrm{start}) \le \mathrm{totalWeight}(T).$$

---

## Proof Overview

- **Cut-Crossing Existence (`crossingEdges_exists`):** While $|S_k| = k + 1 < n$, a pigeonhole argument on `List.finRange n` (`exists_not_mem_of_lt`) produces an unvisited vertex $v \notin S_k$. Connectivity of $G$ gives a path from $s \in S_k$ to $v$, which must cross $(S_k, V \setminus S_k)$ (`reach_crosses_cut`), guaranteeing a minimum-weight crossing edge $e$.
- **Tree-Growing Induction (`primStep_inv`, `primLoop_invariant`):** Because all edges of $E_k$ have both endpoints in $S_k$, reachability from $S_k$ stays inside $S_k$ (`reach_stays_in`), so the crossing edge $e$ cannot connect two already-reachable vertices; adding $e$ preserves `IsForest`, extends connectivity to the new vertex $\mathrm{newV} \notin S_k$, and increments both $|S_k|$ and $|E_k|$.
- **Cut-Exchange Safe-Edge Step (`primStep_extends_optimal`, `primLoop_safe_mst`):** Given any spanning tree $T \supseteq E_k$, if the minimum-weight crossing edge $e$ is not in $T$, `forest_cut_edge_exists` locates an edge $f \in T$ crossing $(S_k, V \setminus S_k)$ whose removal disconnects $e.u$ from $e.v$. By minimality of $e$, $e.w \le f.w$, and since $f$ crosses $S_k$ we have $f \notin E_k$. Applying `spanningTree_exchange` swaps $f$ out for $e$, producing a spanning tree $T' \supseteq e :: E_k$ with $\mathrm{totalWeight}(T') \le \mathrm{totalWeight}(T)$.
- **Global Optimality (`primMST_optimal`):** At $k = n - 1$, $|S_{n-1}| = n$ with `Nodup` implies $S_{n-1}$ contains every vertex of $\mathrm{Fin}\ n$ (`forall_mem_of_nodup_eq`), so $\mathrm{primMST}\ G\ \mathrm{start}$ is a spanning tree contained in some spanning tree $T'$ with $\mathrm{totalWeight}(T') \le \mathrm{totalWeight}(T)$. Since a spanning tree contained in a forest has the exact same edge set (`spanningTree_subset_forest_eq`), their total weights coincide.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Weighted undirected edges & reachability | `Algorithms.PrimMSTAlgorithm.Edge`, `Algorithms.PrimMSTAlgorithm.Reach` |
| Acyclic forest, spanning tree, MST predicates | `Algorithms.PrimMSTAlgorithm.IsForest`, `Algorithms.PrimMSTAlgorithm.IsSpanningTree`, `Algorithms.PrimMSTAlgorithm.IsMST` |
| Forest cut-exchange & spanning tree swap | `Algorithms.PrimMSTAlgorithm.forest_cut_edge_exists`, `Algorithms.PrimMSTAlgorithm.spanningTree_exchange` |
| Prim state, greedy step, loop, and MST algorithm | `Algorithms.PrimMSTAlgorithm.PrimState`, `Algorithms.PrimMSTAlgorithm.primStep`, `Algorithms.PrimMSTAlgorithm.primLoop`, `Algorithms.PrimMSTAlgorithm.primMST` |
| Tree-growing invariant ($\lvert S \rvert = k + 1$, acyclic tree spanning $S$) | `Algorithms.PrimMSTAlgorithm.primLoop_invariant` |
| Safe-edge invariant ($E_k \subseteq T^*$ for some MST $T^*$) | `Algorithms.PrimMSTAlgorithm.primLoop_safe_mst` |
| Spanning tree correctness after $n - 1$ steps | `Algorithms.PrimMSTAlgorithm.primMST_isSpanningTree` |
| End-to-end MST optimality | `Algorithms.PrimMSTAlgorithm.primMST_optimal`, `Algorithms.PrimMSTAlgorithm.primMST_isMST` |
