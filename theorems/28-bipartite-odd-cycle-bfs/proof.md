# Bipartite Graph Characterization (2-Colorability $\iff$ No Odd Cycle)

## Historical Context

Dénes König (1936) proved the fundamental structural characterization of bipartite graphs in his classic monograph *Theorie der endlichen und unendlichen Graphen*: an undirected graph is 2-colorable if and only if it contains no odd-length cycle (equivalently, no odd-length closed walk). Algorithmically, this characterization directly justifies the linear-time BFS 2-coloring test, which assigns each vertex the parity of its shortest-path distance from a root of its connected component and certifies bipartiteness unless an edge connects two vertices of equal distance parity (forming an odd closed walk).

## Theorem Statement

Let $G = (V, E)$ be a finite undirected graph on $V = \{0, \dots, n - 1\}$ (`Fin n`) with symmetric adjacency `G.adj`. A map $c : V \to \mathrm{Bool}$ is a valid 2-coloring (`IsTwoColoring G c`) if $c(u) \neq c(v)$ for every edge $\{u, v\} \in E$, and `TwoColorable G` asserts the existence of such a $c$. Let `Walk G u v k` denote an undirected walk of edge-length $k$, and let `HasOddClosedWalk G` assert $\exists u \in V, k \in \mathbb{N}$ such that `Walk G u u k` and $k \equiv 1 \pmod 2$.

**Theorem (König 1936).**
1. **Necessity (`twoColorable_no_odd_closed_walk`):** If `TwoColorable G`, then `¬ HasOddClosedWalk G`.
2. **BFS Distance Specification (`bfsDist_spec`):** For every connected pair $(s, v)$, `bfsDist G s v` is the exact minimum walk length from $s$ to $v$.
3. **BFS Parity Coloring (`bfsParityColor_isTwoColoring`):** If `¬ HasOddClosedWalk G`, then assigning each vertex $v$ the parity of its BFS distance from its canonical component representative `compRep G v` defines a valid 2-coloring `bfsParityColor G`.
4. **Full Characterization (`bipartite_iff_no_odd_closed_walk`):**
   $$\mathrm{TwoColorable}(G) \iff \neg \mathrm{HasOddClosedWalk}(G).$$

## Proof Overview

1. **Walk-Parity Invariant (`coloring_walk_parity` & `twoColorable_no_odd_closed_walk`):**
   By induction on `Walk G u v k`, any valid 2-coloring flips color at every edge, so $c(v) = c(u)$ when $k$ is even and $c(v) = \neg c(u)$ when $k$ is odd. A closed walk $u \leadsto u$ of odd length would force $c(u) = \neg c(u)$, a contradiction.

2. **Canonical Component Representatives & BFS Distances (`compRep`, `bfsDist`):**
   Using the well-ordering principle on $\mathbb{N}$ (`exists_min_nat`) and on `Fin n` (`exists_min_fin`), every vertex $v$ has a unique minimum-index vertex `compRep G v` in its connected component, and connected vertices share the exact same representative (`compRep_eq_of_connected`). Every connected pair $(s, v)$ has a minimum walk length `bfsDist G s v`.

3. **BFS Distance Parity Coloring (`bfsParityColor_isTwoColoring`):**
   Suppose `¬ HasOddClosedWalk G` and let $\{u, v\}$ be an edge. Then $u$ and $v$ lie in the same connected component with common root $r = \mathrm{compRep}(u) = \mathrm{compRep}(v)$. Let $d_u = \mathrm{bfsDist}(r, u)$ and $d_v = \mathrm{bfsDist}(r, v)$. Concatenating a shortest walk $r \leadsto u$, the edge $(u, v)$, and the reversal of a shortest walk $r \leadsto v$ (`Walk.reverse`) yields a closed walk $r \leadsto r$ of length $d_u + 1 + d_v$. Since no odd closed walk exists, $d_u + 1 + d_v$ is even, forcing $d_u \not\equiv d_v \pmod 2$ and hence `bfsParityColor G u ≠ bfsParityColor G v`.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Finite undirected graph | `Algorithms.BipartiteOddCycle.UGraph` |
| Valid 2-coloring & 2-colorability | `IsTwoColoring`, `TwoColorable` |
| Undirected walk & odd closed walk | `Walk`, `HasOddClosedWalk` |
| Walk-parity invariant & necessity | `coloring_walk_parity`, `twoColorable_no_odd_closed_walk` |
| Canonical component representative | `compRep`, `compRep_eq_of_connected` |
| Shortest-path (BFS) distance | `bfsDist`, `bfsDist_spec` |
| BFS distance parity coloring | `bfsParityColor`, `bfsParityColor_isTwoColoring` |
| König's full iff characterization | `bipartite_iff_no_odd_closed_walk` |
