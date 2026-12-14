# Minimum Spanning Trees: Cut Property, Cycle Property & Kruskal/Prim Optimality

## Historical Context

The Minimum Spanning Tree (MST) problem was first studied by Otakar Borůvka in 1926 for the design of an electrical distribution network in Moravia, followed by Joseph B. Kruskal (1956) and Robert C. Prim (1957, rediscovering Vojtěch Jarník's 1930 algorithm). All three classical greedy MST algorithms are unified by two dual structural theorems on weighted undirected graphs—the **Cut Property** and the **Cycle Property** (later generalized to matroids by Rado and Edmonds)—which certify when an edge is guaranteed to belong to an MST or guaranteed to be excluded from every MST.

## Theorem Statement

Let $G = (V, E, w)$ be a finite weighted undirected simple graph on $V = \{0, \dots, n - 1\}$ (`Fin n`). A **spanning tree** $T \subseteq E$ is a connected undirected spanning subgraph in which every edge is a bridge (equivalently, connected and acyclic / minimal connected spanning subgraph). $T$ is a **Minimum Spanning Tree (MST)** if $T$ minimizes `totalWeight G T` over all spanning trees of $G$.

**Theorem (Cut Property, Cycle Property & Greedy Safe-Edge Soundness).**
1. **Spanning-Tree Exchange (`tree_exchange`):** If $T$ is a spanning tree of $G$, $e = \{a, b\} \in E \setminus T$, and $f = \{c, d\} \in T$ separates $a$ and $b$ in $T \setminus \{f\}$, then $T' = (T \setminus \{f\}) \cup \{e\}$ is a spanning tree of $G$ with $\mathrm{weight}(T') + w(f) = \mathrm{weight}(T) + w(e)$.
2. **Cut Property (`cut_property_exists`, `cut_property_unique`):** Let $S : V \to \{\mathrm{false}, \mathrm{true}\}$ be any cut of $G$.
   - If $e = \{a, b\}$ is a minimum-weight edge of $G$ crossing $S$ ($S(a) \neq S(b)$) and $G$ admits an MST, then $e$ belongs to some MST of $G$.
   - If $e = \{a, b\}$ is the *strictly* lightest edge crossing $S$, then $e$ belongs to **every** MST of $G$.
3. **Cycle Property (`cycle_property`):** If $e = \{a, b\}$ closes a cycle in $G$ whose other edges are all strictly lighter than $w(a, b)$ (`LighterPath G (G.weight a b) a b`), then $e$ belongs to **no** MST of $G$.
4. **Greedy Safe-Edge Soundness (`safe_edge_of_min_cut`):** If $A \subseteq T$ for some MST $T$, $S$ is a cut respected by $A$ (no edge of $A$ crosses $S$), and $e = \{a, b\}$ is a minimum-weight edge of $G$ crossing $S$, then $A \cup \{e\} \subseteq T'$ for some MST $T'$. This invariant simultaneously establishes the correctness of both **Kruskal's algorithm** (taking $S$ to be the connected component of $a$ in $A$) and **Prim's algorithm** (taking $S$ to be the growing tree vertex set).

## Proof Overview

1. **Component Dichotomy & Exchange (`reachable_removeEdge_dichotomy`, `reachable_addEdge_dichotomy`, `tree_exchange`):**
   - Removing any edge $f = \{c, d\}$ from a connected graph $T$ partitions $V$ into the components of $c$ and $d$ in $T \setminus \{f\}$. Since $a$ and $b$ lie in opposite components, adding $e = \{a, b\}$ reconnects $c$ and $d$, making $T' = (T \setminus \{f\}) \cup \{e\}$ connected.
   - To prove every edge $g = \{x, y\} \in T'$ is a bridge in $T'$: if $g = e$, then $T' \setminus \{e\} = T \setminus \{f\}$ where $a$ and $b$ are disconnected; if $g \in T \setminus \{f\}$ and $x$ were reachable from $y$ in $T' \setminus \{g\} = (T \setminus \{f, g\}) \cup \{e\}$, then `reachable_addEdge_dichotomy` yields a path avoiding $g$ (impossible since $g$ is a bridge in $T$) or paths $x \leadsto a$ and $b \leadsto y$ (or $x \leadsto b$ and $a \leadsto y$) in $T \setminus \{f, g\} \subseteq T \setminus \{f\}$, which together with edge $g = \{x, y\} \in T \setminus \{f\}$ connect $a$ to $b$ in $T \setminus \{f\}$, contradiction!

2. **Simple Paths & Separating Crossing Edges (`exists_simplePath`, `exists_separating_crossing_edge`):**
   Every path in $T$ can be shortcut to a `Nodup` simple path (`SimplePath`). Along a simple path from $a$ to $b$ with $S(a) \neq S(b)$, some edge $f = \{c, d\}$ crosses $S$; because the prefix $a \leadsto c$ and suffix $d \leadsto b$ avoid $f$, reachability between $a$ and $b$ in $T \setminus \{f\}$ would connect $c$ to $d$ in $T \setminus \{f\}$, contradicting that $f$ is a bridge.

3. **Cut, Cycle, and Safe-Edge Theorems:**
   - **Cut Property & Safe-Edge:** If $e \notin T$, swap $e$ for a separating crossing edge $f \in T$. Since $w(e) \le w(f)$, $\mathrm{weight}(T') \le \mathrm{weight}(T)$, so $T'$ is an MST containing $e$ (and still containing $A$, since $A$ respects $S$ so $f \notin A$). If $w(e) < w(f)$, this contradicts minimality of $T$.
   - **Cycle Property:** If $e \in T$, the lighter path from $a$ to $b$ in $G$ must contain an edge $f = \{c, d\}$ leaving $a$'s component in $T \setminus \{e\}$. Swapping $f$ in for $e$ produces a strictly lighter spanning tree, contradicting that $T$ is an MST.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Weighted undirected graph | `Algorithms.MSTCutCycle.WGraph` |
| Spanning tree & MST | `IsSpanningTree`, `IsMST`, `totalWeight` |
| Edge swap operation | `Algorithms.MSTCutCycle.swapEdge` |
| Spanning-tree exchange lemma | `Algorithms.MSTCutCycle.tree_exchange` |
| Separating crossing edge on a tree path | `Algorithms.MSTCutCycle.exists_separating_crossing_edge` |
| Cut Property (existence) | `Algorithms.MSTCutCycle.cut_property_exists` |
| Cut Property (uniqueness) | `Algorithms.MSTCutCycle.cut_property_unique` |
| Cycle Property | `Algorithms.MSTCutCycle.cycle_property` |
| Greedy safe-edge soundness (Kruskal & Prim) | `Algorithms.MSTCutCycle.safe_edge_of_min_cut` |
