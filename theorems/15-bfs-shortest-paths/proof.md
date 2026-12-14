# Breadth-First Search: Unweighted Shortest-Path Optimality

## Historical Context

Breadth-First Search (BFS) was independently discovered by Edward F. Moore (1959) for finding shortest paths out of a maze and by C. Y. Lee (1961) for wire routing on printed circuit boards. By exploring a graph in concentric distance layers $L_0, L_1, L_2, \dots$ outward from a source vertex $s$, BFS computes exact unweighted shortest-path distances from $s$ to every reachable vertex in linear time $O(|V| + |E|)$ and identifies all unreachable vertices.

## Theorem Statement

Let $G = (V, E)$ be a finite directed graph on $V = \mathrm{Fin}\ n$ given by a Boolean adjacency relation `G.adj : Fin n → Fin n → Bool`. Define `PathOfLen G u v k` inductively for directed walks of length $k$ from $u$ to $v$, and let `Reachable G s v := ∃ k, PathOfLen G s v k`.

Define layered BFS (`bfsRun G s k : Fin n → Option Nat`):
- Layer $0$: `bfsRun G s 0 v = some 0` if $v = s$, else `none`.
- Layer $k + 1$: preserve all previously assigned distances; any unassigned vertex $w$ with an incoming edge from some vertex $v$ at distance $k$ receives `some (k + 1)`.
- Final distance: `bfsDist G s v := bfsRun G s n v`.

**Theorem (BFS Unweighted Shortest-Path Optimality).** For every finite directed graph $G$ on $\mathrm{Fin}\ n$, source $s$, target $v$, and $d \in \mathbb{N}$:
1. **Exact Shortest-Path Characterization (`bfsDist_eq_some_iff`):**
   $$\mathrm{bfsDist}\ G\ s\ v = \mathrm{some}\ d \iff \mathrm{PathOfLen}\ G\ s\ v\ d \;\land\; \forall d' < d,\; \neg\,\mathrm{PathOfLen}\ G\ s\ v\ d'.$$
2. **Unreachability Characterization (`bfsDist_eq_none_iff`):**
   $$\mathrm{bfsDist}\ G\ s\ v = \mathrm{none} \iff \neg\,\mathrm{Reachable}\ G\ s\ v.$$

## Proof Overview

1. **Layer Invariant (`bfsRun_inv`):** By induction on the layer number $k$, we prove:
   $$\mathrm{bfsRun}\ G\ s\ k\ v = \mathrm{some}\ d \iff d \le k \;\land\; \mathrm{IsShortestDist}\ G\ s\ v\ d.$$
   - *Base case ($k = 0$):* Only $s$ has a path of length $0$, and `bfsRun G s 0` assigns `some 0` exclusively to $s$.
   - *Inductive step ($k \to k + 1$):*
     - If `bfsRun G s k w = some d₀`, then $d_0 \le k$ is already the unique shortest-path distance to $w$, and `bfsStep` preserves `some d₀`.
     - If `bfsRun G s k w = none`, then by the well-ordering principle on $\mathbb{N}$ (`exists_min_nat`), $w$ has no path of length $\le k$. If $w$ has a predecessor $v$ at distance $k$, extending the length-$k$ path to $v$ yields a shortest path of length $k + 1$ to $w$. Conversely, if $w$ has shortest-path length $k + 1$, the penultimate vertex $v$ on that path must have shortest-path length exactly $k$ (any shorter path to $v$ would yield a shorter path to $w$), so $v$ is in layer $k$ and `bfsStep` assigns `some (k + 1)` to $w$.

2. **Pigeonhole Simple-Path Bound (`pigeonhole`, `pathOfLen_short`):**
   - We prove the finite pigeonhole principle (`pigeonhole`) on `Fin m → Fin n` for $n < m$ by induction on $n$.
   - Any path of length $k \ge n$ visits $k + 1 > n$ vertices (`pathOfLen_to_fun`), so by `pigeonhole` some vertex repeats at indices $i < j$. Splicing out the cycle yields a strictly shorter path of length $i + (k - j) < k$. By well-founded recursion on $k$, every reachable vertex has a path of length $d < n \le n$.

3. **Completeness at Layer $n$ (`bfsDist_eq_some_iff`, `bfsDist_eq_none_iff`):**
   - Because every shortest path has length $< n$, setting $k = n$ in `bfsRun_inv` removes the $d \le n$ side condition, yielding both main equivalences directly.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Finite directed graph on $\mathrm{Fin}\ n$ | `Algorithms.BFSShortestPaths.Digraph` |
| Directed path of length $k$ | `Algorithms.BFSShortestPaths.PathOfLen` |
| Reachability and shortest-distance predicate | `Reachable`, `IsShortestDist` |
| Finite pigeonhole principle | `Algorithms.BFSShortestPaths.pigeonhole` |
| Simple-path length bound ($d < n$) | `Algorithms.BFSShortestPaths.pathOfLen_short` |
| Layered BFS step, run, and final distance | `hasPredecessorAt`, `bfsStep`, `bfsRun`, `bfsDist` |
| Layer-$k$ invariant | `Algorithms.BFSShortestPaths.bfsRun_inv` |
| Shortest-path optimality theorem | `Algorithms.BFSShortestPaths.bfsDist_eq_some_iff` |
| Unreachability theorem | `Algorithms.BFSShortestPaths.bfsDist_eq_none_iff` |
