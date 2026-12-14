# Bellman–Ford Algorithm: Shortest Paths & Negative-Cycle Detection

## Historical Context

Independently formulated by Lester R. Ford Jr. (1956), Richard Bellman (1958), and Edward F. Moore (1959), the Bellman–Ford algorithm solves the single-source shortest-path problem on directed graphs with arbitrary **integer** (including negative) edge weights. Unlike Dijkstra's greedy algorithm—which fails in the presence of negative edges—Bellman–Ford performs dynamic programming over the maximum number of edges $k$ in a walk, guaranteeing both exact shortest-walk distances after $n - 1$ rounds (when no negative-weight cycle is reachable) and sound detection of reachable negative-weight cycles on the $n$-th round.

## Theorem Statement

Let $G = (V, w)$ be a weighted directed graph on $V = \{0, \dots, n - 1\}$ (`Fin n`) with partial integer edge weights $w : V \times V \to \mathbb{Z} \cup \{\infty\}$ (`Option Int`), and fix a source $s \in V$. Define the $k$-round Bellman–Ford table `bfDist G s k v : Option Int` by:
- `bfDist G s 0 v = some 0` if $v = s$, else `none`;
- `bfDist G s (k + 1) v = min(bfDist G s k v, min_{u → v} (bfDist G s k u + w(u, v)))`.

**Theorem (Bellman 1958, Ford 1956).**
1. **Round-$k$ Exactness (`bfDist_exact_at_most_k`):** For every $k \ge 0$ and $v \in V$, `bfDist G s k v = some d` iff $d$ is the minimum weight over all walks from $s$ to $v$ of at most $k$ edges, and `bfDist G s k v = none` iff no walk of at most $k$ edges reaches $v$.
2. **Optimality & Stability Without Negative Cycles (`bellman_ford_no_neg_cycle`):** If $n > 0$ and no negative-weight cycle is reachable from $s$, then:
   - `bfDist G s (n - 1) v` equals the exact minimum weight over **all** walks from $s$ to $v$ of arbitrary length (and `none` iff $v$ is unreachable);
   - the $n$-th relaxation round makes no improvement: `bfDist G s n v = bfDist G s (n - 1) v` for all $v \in V$.
3. **Negative-Cycle Detection (`bellman_ford_neg_cycle_detection`):** If $n > 0$ and the $n$-th round strictly improves some vertex's distance (`ltOpt (bfDist G s n v) (bfDist G s (n - 1) v)`), then there exists a negative-weight cycle reachable from $s$.

## Proof Overview

1. **Round-$k$ Exactness (`bfDist_sound`, `bfDist_le_walk`, `bfDist_exact_at_most_k`):**
   By induction on $k$: any finite value produced by `relaxIncomingBelow` either came from round $k$ (witnessed by a walk of $\le k$ edges) or from relaxing an edge $u \to v$ (extending a walk of $\le k$ edges to $\le k + 1$ edges). Conversely, any walk of length $m \le k + 1$ is either empty or ends with an edge $u \to v$ preceded by a walk of length $m - 1 \le k$, which is upper-bounded by the $k$-th round and relaxed into round $k + 1$.

2. **Cycle Decomposition (`walk_decompose_cycle`):**
   An explicit walk `WalkData G u v k d` of length $k \ge n$ visits $k + 1 \ge n + 1$ vertices `walkVertex p i` in `Fin n`. By the Pigeonhole Principle, two indices $0 \le i < j \le n$ visit the same vertex $x$. Splitting `p` at $i$ and $j$ (`walk_split_two`) decomposes the walk into a prefix $u \leadsto x$ ($k_1$ edges, weight $d_1$), a non-empty cycle $x \leadsto x$ ($k_2 = j - i > 0$ edges, weight $d_2$), and a suffix $x \leadsto v$ ($k_3$ edges, weight $d_3$) with $k_1 + k_2 + k_3 = k$ and $d_1 + d_2 + d_3 = d$.

3. **Cycle-Peeling Shortening (`walk_shorten_no_neg_cycle`):**
   If no negative-weight cycle is reachable from $s$, then $d_2 \ge 0$, so excising the cycle and concatenating the prefix and suffix (`walkAppend`) yields a strictly shorter walk of length $k_1 + k_3 < k$ and weight $d_1 + d_3 \le d$. By strong induction on $k$, every walk from $s$ to $v$ can be replaced by a walk of length $\le n - 1$ with no greater weight.

4. **Optimality, Stability, and Negative-Cycle Detection:**
   Combining round-$(n-1)$ exactness with cycle-peeling shortening proves global optimality of `bfDist G s (n - 1)` and shows `bfDist G s n v = bfDist G s (n - 1) v` (since any walk of length $\le n$ can be shortened to $\le n - 1$ without increasing weight). Strict improvement on round $n$ therefore contradicts stability, yielding a reachable negative-weight cycle.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Integer-weighted directed graph | `Algorithms.BellmanFord.IntWDiGraph` |
| Explicit walk & propositional walk | `WalkData`, `Walk` |
| Bellman–Ford $k$-round DP table | `Algorithms.BellmanFord.bfDist` |
| Round-$k$ exactness | `Algorithms.BellmanFord.bfDist_exact_at_most_k` |
| Walk cycle decomposition ($k \ge n$) | `Algorithms.BellmanFord.walk_decompose_cycle` |
| Walk shortening without negative cycles | `Algorithms.BellmanFord.walk_shorten_no_neg_cycle` |
| Global optimality & round-$n$ stability | `Algorithms.BellmanFord.bellman_ford_no_neg_cycle` |
| Negative-cycle detection on round $n$ | `Algorithms.BellmanFord.bellman_ford_neg_cycle_detection` |
