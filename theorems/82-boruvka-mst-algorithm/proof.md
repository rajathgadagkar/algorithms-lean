# Theorem 82: Borůvka's MST Algorithm — Parallel Safe-Edge Halving & Logarithmic Convergence

## Historical Context

**Otakar Borůvka** (1926, *"O jistém problému minimálním"*, *Práce Moravské Přírodovědecké Společnosti* 3:37–58) published the earliest known algorithm for the minimum spanning tree (MST) problem while designing an efficient electrical power network for Moravia — predating both Jarník (1930) and Kruskal (1956). Later rediscovered by Choquet (1938), Florek et al. (1951), and Sollin (1965), Borůvka's algorithm operates in synchronous parallel rounds: starting from the empty forest ($n$ singleton components), each round simultaneously selects for every connected component its cheapest outgoing edge and merges all chosen edges into the forest. Because every component merges with at least one other component in each round, the number of connected components drops by at least a factor of $2$ per round, yielding an exact MST in at most $\lfloor \log_2 n \rfloor$ parallel rounds and $O(E \log V)$ sequential time.

---

## Theorem Statement

Let $G : \mathrm{List}\ (\mathrm{Edge}\ n)$ be a connected weighted undirected graph on $\mathrm{Fin}\ n$ with distinct edge weights (`DistinctWeights G`), and let $T$ be an MST of $G$. For any forest $F \subseteq G$, let `compReps F` be the list of canonical connected-component representatives (minimum vertex in each component), `numComponents F := (compReps F).length`, and `boruvkaRound G F` be the deduplicated union of $F$ with the cheapest outgoing edge `cheapestEdge G F r` of every component $r \in \mathrm{compReps}\ F$. Let `boruvkaIter G k F` iterate `boruvkaRound G` for $k$ rounds.

1. **Unique MST Safe-Edge Property (`unique_mst_safe_edge`):**
   Under `DistinctWeights G`, any minimum-weight edge $e \in G$ crossing a cut $(S, V \setminus S)$ belongs to **every** MST $T$ of $G$.
2. **Parallel Round Safety & Acyclicity (`boruvkaRound_subset_mst`, `boruvkaRound_isForest`):**
   If $F \subseteq T$, then $\mathrm{boruvkaRound}\ G\ F \subseteq T$, and because $\mathrm{boruvkaRound}\ G\ F$ is duplicate-free and contained in the forest $T$, it is an acyclic forest (`IsForest (boruvkaRound G F)`).
3. **Component Halving per Round (`boruvkaRound_halves_components`, `boruvkaRound_halves_div`):**
   Whenever $\mathrm{numComponents}\ F \ge 2$, a single Borůvka round reduces the component count by at least half:
   $$2 \cdot \mathrm{numComponents}(\mathrm{boruvkaRound}\ G\ F) \le \mathrm{numComponents}\ F, \qquad \mathrm{numComponents}(\mathrm{boruvkaRound}\ G\ F) \le \lfloor \mathrm{numComponents}\ F / 2 \rfloor.$$
4. **Logarithmic Parallel Convergence to the Unique MST (`boruvkaIter_reaches_mst`):**
   For any $k \in \mathbb{N}$ with $n < 2^{k+1}$ (in particular $k = \lfloor \log_2 n \rfloor$), $\mathrm{boruvkaIter}\ G\ k\ []$ is an MST of $G$ with the exact same edge set as $T$.

---

## Proof Overview

- **Cut-Exchange under Distinct Weights (`unique_mst_safe_edge`):** Suppose $e \in G$ is a minimum-weight edge crossing $(S, V \setminus S)$ and $e \notin T$. By `forest_cut_edge_exists`, $T$ contains a cut-crossing edge $f$ whose removal disconnects $e.u$ from $e.v$. Minimality gives $e.w \le f.w$, and `DistinctWeights G` with $e \ne f$ strengthens this to $e.w < f.w$. Swapping $f$ for $e$ via `spanningTree_exchange` produces a spanning tree strictly lighter than $T$, contradicting `IsMST G T`.
- **Parallel Safety & Acyclicity (`boruvkaRound_subset_mst`, `boruvkaRound_isForest`):** For each component representative $r \in \mathrm{compReps}\ F$, the predicate `Reach F r` defines a cut, and `cheapestEdge G F r` is a minimum-weight edge crossing it. Hence every newly selected edge belongs to $T$ by `unique_mst_safe_edge`, so the entire deduplicated round output is a duplicate-free subset of $T$ and therefore a forest (`isForest_of_nodup_subset`).
- **Double-Counting Fiber Halving (`two_mul_length_le_of_fibers`, `boruvkaRound_halves_components`):** Every new component representative $r' \in \mathrm{compReps}\ F'$ corresponds to an old component $r_1 = \mathrm{compRep}\ F\ r'$. Since $\mathrm{numComponents}\ F \ge 2$ and $G$ is connected, $r_1$'s component has a cheapest outgoing edge $e \in F'$ connecting $r_1$ to a vertex $w$ in a distinct old component $r_2 = \mathrm{compRep}\ F\ w \ne r_1$, which now maps to the same new component $r'$. Thus every fiber of `compRep F'` over `compReps F'` contains at least two distinct elements of `compReps F`, so $2 \cdot |\mathrm{compReps}\ F'| \le |\mathrm{compReps}\ F|$.
- **Logarithmic Convergence (`boruvkaIter_component_bound`, `boruvkaIter_reaches_mst`):** Induction on $k$ shows that either $\mathrm{numComponents}(\mathrm{boruvkaIter}\ G\ k\ F) \le 1$ or $2^k \cdot \mathrm{numComponents}(\mathrm{boruvkaIter}\ G\ k\ F) \le \mathrm{numComponents}\ F$. Starting from $F = []$ ($\mathrm{numComponents}\ [] = n$) with $n < 2^{k+1}$ forces $\mathrm{numComponents}(\mathrm{boruvkaIter}\ G\ k\ []) \le 1$, hence connectivity (`isConnected_of_numComponents_le_one`). Combined with `boruvkaIter_isForest` and `boruvkaIter_subset_mst`, the output is a spanning tree contained in $T$, so `spanningTree_subset_forest_eq` proves it has the exact same edge set and weight as $T$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Weighted undirected edges, reachability, forest, spanning tree, MST | `Algorithms.BoruvkaMSTAlgorithm.Edge`, `Reach`, `IsForest`, `IsSpanningTree`, `IsMST` |
| Distinct-weights assumption | `Algorithms.BoruvkaMSTAlgorithm.DistinctWeights` |
| Unique MST safe-edge theorem | `Algorithms.BoruvkaMSTAlgorithm.unique_mst_safe_edge` |
| Canonical component representatives & component count | `Algorithms.BoruvkaMSTAlgorithm.compRep`, `compReps`, `numComponents` |
| Parallel Borůvka round & $k$-round iteration | `Algorithms.BoruvkaMSTAlgorithm.boruvkaRound`, `boruvkaIter` |
| Parallel round MST safety & acyclicity | `Algorithms.BoruvkaMSTAlgorithm.boruvkaRound_subset_mst`, `boruvkaRound_isForest` |
| Fiber double-counting & component halving | `Algorithms.BoruvkaMSTAlgorithm.two_mul_length_le_of_fibers`, `boruvkaRound_halves_components`, `boruvkaRound_halves_div` |
| Logarithmic convergence to the unique MST | `Algorithms.BoruvkaMSTAlgorithm.boruvkaIter_component_bound`, `boruvkaIter_reaches_mst` |
