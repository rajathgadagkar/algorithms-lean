# Floyd–Warshall All-Pairs Shortest Paths

## Historical Context

Independently discovered by Bernard Roy (1959), Robert W. Floyd (1962), and Stephen Warshall (1962) (with transitive-closure roots in Kleene 1956), the Floyd–Warshall algorithm computes exact shortest-path distances between **every** pair of vertices in a weighted directed graph in $\Theta(n^3)$ time. Unlike single-source algorithms such as Dijkstra or Bellman–Ford, Floyd–Warshall performs dynamic programming over the set of allowed **intermediate vertices** $\{0, \dots, k - 1\}$, extending the optimal path table one pivot vertex at a time and naturally supporting negative edge weights whenever no negative-weight cycle exists.

## Theorem Statement

Let $G = (V, w)$ be a weighted directed graph on $V = \{0, \dots, n - 1\}$ (`Fin n`) with partial integer edge weights $w : V \times V \to \mathbb{Z} \cup \{\infty\}$ (`Option Int`). For $k \in \mathbb{N}$, define `WalkUnder G k u v d` to hold when there is a directed walk from $u$ to $v$ of total weight $d$ whose strictly intermediate vertices all have index $< k$, and let `Walk G u v d` denote an unrestricted directed walk. Define the Floyd–Warshall DP table `fwDist G k u v : Option Int` by:
- `fwDist G 0 u v = min(0, w(u, v))` if $u = v$, else `w(u, v)`;
- `fwDist G (k + 1) u v = min(fwDist G k u v, fwDist G k u k + fwDist G k k v)` for $k < n$.

Assume `NoNegCycle G` (every closed directed walk has weight $\ge 0$).

**Theorem (Roy 1959, Floyd 1962, Warshall 1962).**
1. **$k$-Intermediate-Vertex Invariant (`fwDist_exact_under`):** For every $k \le n$ and $u, v \in V$:
   - `fwDist G k u v = some d` iff $d$ is the exact minimum weight over all walks `WalkUnder G k u v`;
   - `fwDist G k u v = none` iff no walk `WalkUnder G k u v` exists.
2. **All-Pairs Shortest Paths (`floyd_warshall_apsp`):** For every $u, v \in V$:
   - `fwDist G n u v = some d` iff $d$ is the exact minimum weight over **all** directed walks `Walk G u v` of arbitrary length;
   - `fwDist G n u v = none` iff $v$ is unreachable from $u$.
3. **Negative-Cycle Detection (`floyd_warshall_neg_cycle_detection`):** If `fwDist G n u u < 0` for any $u \in V$, then `G` contains a negative-weight directed cycle (`¬ NoNegCycle G`).
4. **All-Pairs Triangle Inequality (`floyd_warshall_triangle`):** Under `NoNegCycle G`, `fwDist G n u v ≤ fwDist G n u x + fwDist G n x v` for all $u, x, v \in V$.

## Proof Overview

1. **Soundness (`fwDist_sound`):**
   By induction on $k$ (without needing `NoNegCycle`), any finite value produced by `fwDist G k u v` either comes from the $k = 0$ base case (empty walk or single edge) or from the recurrence at $k + 1$ by either keeping a `WalkUnder G k u v` or splicing `WalkUnder G k u k` and `WalkUnder G k k v` through the pivot vertex $k < k + 1$ (`WalkUnder.append_via`).

2. **Pivot Decomposition (`walkUnder_succ_decompose`):**
   By structural induction on a walk `WalkUnder G (k + 1) u v d`, either the walk never uses vertex $k$ as an intermediate vertex (giving a `WalkUnder G k u v d'` with $d' \le d$), or it splits at its first and last visits to $k$ into a prefix `WalkUnder G k u k d1`, a suffix `WalkUnder G k k v d2`, and zero or more intermediate closed walks $k \leadsto k$ (each of weight $\ge 0$ by `NoNegCycle G`), which can be excised without increasing weight to give $d_1 + d_2 \le d$.

3. **Lower-Bound Optimality (`fwDist_le_walkUnder` & `fwDist_exact_under`):**
   By induction on $k \le n$, applying `walkUnder_succ_decompose` shows `fwDist G k u v ≤ some d` for every `WalkUnder G k u v d`. Combining soundness and the lower bound establishes exactness for all $k \le n$.

4. **All-Pairs Optimality, Negative Cycles, and Triangle Inequality:**
   Since every vertex in `Fin n` has index $< n$, `WalkUnder G n u v d ↔ Walk G u v d` (`walkUnder_n_iff_walk`), immediately yielding `floyd_warshall_apsp`. Soundness on the diagonal `fwDist G n u u` witnesses a negative closed walk whenever a diagonal entry is negative (`floyd_warshall_neg_cycle_detection`), and walk concatenation gives the all-pairs triangle inequality (`floyd_warshall_triangle`).

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Weighted directed graph | `Algorithms.FloydWarshall.WDiGraph` |
| Walk with intermediate vertices $< k$ | `Algorithms.FloydWarshall.WalkUnder` |
| Unrestricted directed walk | `Algorithms.FloydWarshall.Walk` |
| Floyd–Warshall DP table | `Algorithms.FloydWarshall.fwDist` |
| Pivot decomposition lemma | `Algorithms.FloydWarshall.walkUnder_succ_decompose` |
| $k$-intermediate-vertex invariant | `Algorithms.FloydWarshall.fwDist_exact_under` |
| All-pairs shortest-path optimality | `Algorithms.FloydWarshall.floyd_warshall_apsp` |
| Negative-cycle detection on diagonal | `Algorithms.FloydWarshall.floyd_warshall_neg_cycle_detection` |
| All-pairs triangle inequality | `Algorithms.FloydWarshall.floyd_warshall_triangle` |
