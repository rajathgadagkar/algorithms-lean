# Theorem 59: Bridges (Cut-Edges) — Cycle Dichotomy & Tarjan Low-Link Criterion

## Historical Context

A **bridge** (or **cut-edge**) of an undirected graph $G$ is an edge whose removal increases the number of connected components (equivalently, disconnects its own endpoints). Identifying all bridges is fundamental to network reliability, 2-edge-connectivity, and ear decompositions. While the classical **bridge–cycle dichotomy** characterizes bridges as edges lying on no simple cycle, **Robert E. Tarjan** (1974, *"A note on finding the bridges of a graph"*, *Information Processing Letters* 2(6):160–161) gave the first linear-time $O(V + E)$ algorithm using depth-first search (DFS) discovery times $\mathrm{disc}(v)$ and **low-link** values $\mathrm{low}(v)$, proving that a DFS tree edge $(u, v)$ is a bridge whenever $\mathrm{low}(v) > \mathrm{disc}(u)$.

---

## Theorem Statement

Let $G = (\mathrm{Fin}\ n, \mathrm{adj})$ be a finite undirected simple graph (`SimpleGraph n`), and let `removeEdge G u v` denote $G \setminus \{\{u, v\}\}$. An edge $\{u, v\}$ is a **bridge** (`IsBridge G u v`) if $G.\mathrm{adj}\ u\ v$ and $\neg \mathrm{Reachable}\ (\mathrm{removeEdge}\ G\ u\ v)\ u\ v$.

1. **Bridge–Cycle Dichotomy (`isBridge_iff_no_simple_cycle`):**
   For every edge $G.\mathrm{adj}\ u\ v$,
   $$\mathrm{IsBridge}\ G\ u\ v \iff \neg \exists c,\ \mathrm{IsSimpleCycle}\ G\ c \land \mathrm{EdgeOnCycle}\ u\ v\ c,$$
   where a simple cycle is a `Nodup` walk $c$ of length $\ge 3$ whose last vertex is adjacent to its first.
2. **Subtree Cut Bridge Criterion (`tarjan_subtree_cut_bridge`) & Tarjan Low-Link Soundness (`tarjan_lowlink_bridge`):**
   Let $\mathrm{disc} : \mathrm{Fin}\ n \to \mathbb{N}$ be DFS discovery times, $(u, v)$ a DFS tree edge with subtree $S_v$ ($S_v(v)$ and $\neg S_v(u)$), and $\mathrm{low}_v \in \mathbb{N}$ a low-link value such that every non-tree edge $(x, y)$ leaving $S_v$ reaches an ancestor $y$ of $u$ ($\mathrm{disc}(y) \le \mathrm{disc}(u)$) and satisfies $\mathrm{low}_v \le \mathrm{disc}(y)$. If $\mathrm{low}_v > \mathrm{disc}(u)$, then $\mathrm{IsBridge}\ G\ u\ v$.

---

## Proof Overview

- **Loop-Erasure (`walk_to_simplePath`):** By induction on walk length, any walk from $u$ to $v$ containing a repeated vertex $x$ (`exists_dup_split`) can be shortcut by deleting the intermediate loop, yielding a `Nodup` simple path with the same endpoints.
- **Bridge–Cycle Dichotomy:**
  - ($\Leftarrow$) If $\{u, v\}$ is not a bridge, there is a walk from $u$ to $v$ in $G \setminus \{\{u, v\}\}$. Loop-erasure produces a simple path $q$ from $u$ to $v$ in $G \setminus \{\{u, v\}\}$; since $G$ is loopless and $\{u, v\}$ is absent, $|q| \ge 3$, so closing $q$ with edge $(v, u)$ forms a simple cycle in $G$ containing $\{u, v\}$.
  - ($\Rightarrow$) Conversely, if $\{u, v\}$ lies on a simple cycle $c$ (either as a consecutive pair or as the closing edge), deleting $\{u, v\}$ from $c$ leaves a path connecting $u$ and $v$ in $G \setminus \{\{u, v\}\}$ (using `Nodup` and $|c| \ge 3$ to guarantee $\{u, v\}$ occurs nowhere else on $c$).
- **Tarjan Low-Link Criterion:** If $\mathrm{low}_v > \mathrm{disc}(u)$, then no non-tree edge $(x, y)$ can leave $S_v$ (as it would force $\mathrm{low}_v \le \mathrm{disc}(y) \le \mathrm{disc}(u) < \mathrm{low}_v$). Hence no edge of $G \setminus \{\{u, v\}\}$ crosses out of $S_v$, so any path starting at $v \in S_v$ in $G \setminus \{\{u, v\}\}$ remains inside $S_v$ and can never reach $u \notin S_v$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Bridge (cut-edge) definition | `Algorithms.BridgesCutEdges.IsBridge` |
| Loop-erasure to simple path | `Algorithms.BridgesCutEdges.walk_to_simplePath` |
| Simple cycle & edge membership | `Algorithms.BridgesCutEdges.IsSimpleCycle`, `EdgeOnCycle` |
| Bridge–Cycle Dichotomy | `Algorithms.BridgesCutEdges.isBridge_iff_no_simple_cycle` |
| Subtree Cut Bridge Criterion | `Algorithms.BridgesCutEdges.tarjan_subtree_cut_bridge` |
| Tarjan Low-Link Soundness ($\mathrm{low}(v) > \mathrm{disc}(u)$) | `Algorithms.BridgesCutEdges.tarjan_lowlink_bridge` |
