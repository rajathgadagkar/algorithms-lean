# Topological Sorting & Acyclicity Characterization of DAGs

## Historical Context

In 1962, Arthur B. Kahn published *"Topological Sorting of Large Networks"* in *Communications of the ACM*, introducing a constructive linear-time algorithm for ordering the vertices of a finite directed acyclic graph (DAG) so that every directed edge points strictly forward. Originally motivated by large-scale PERT/CPM project scheduling networks, Kahn's source-peeling procedure and the equivalence between acyclicity and topological sortability became foundational results in graph theory, compiler scheduling, dependency resolution, and partial-order theory (generalizing Szpilrajn's linear extension theorem in the finite setting).

## Theorem Statement

Let $G = (V, E)$ be a finite directed graph on vertex set $V = \{0, 1, \dots, n - 1\}$ (`Fin n`).

- A **directed cycle** in $G$ is a non-empty directed walk from some vertex $v \in V$ back to itself.
- $G$ is a **directed acyclic graph (DAG)** if it contains no directed cycle.
- A **topological ordering** of $G$ is an injective map $\mathrm{pos} : V \to \{0, \dots, n - 1\}$ (hence a bijection on $V$) such that every directed edge $(u, v) \in E$ satisfies $\mathrm{pos}(u) < \mathrm{pos}(v)$.

**Theorem (Kahn 1962).** *A finite directed graph $G$ is a DAG if and only if $G$ admits a topological ordering. Moreover, every nonempty induced subgraph of a finite DAG contains a source vertex (in-degree $0$ within the subgraph), and every topological ordering on `Fin n` is a bijection.*

## Proof Overview

1. **Topological Ordering $\implies$ Acyclicity (`isDAG_of_topoOrder`):**
   By induction on the length of a non-empty directed walk $u \leadsto v$, strict inequality $\mathrm{pos}(u) < \mathrm{pos}(v)$ propagates transitively along edges. A directed cycle $v \leadsto v$ would force $\mathrm{pos}(v) < \mathrm{pos}(v)$, a contradiction.

2. **Source Existence in Nonempty Subsets (`exists_source_of_dag`):**
   Suppose a nonempty vertex subset $S \subseteq V$ of a DAG $G$ had no source. Then every $v \in S$ has an incoming neighbor $\mathrm{pred}(v) \in S$. Starting from any $v_0 \in S$ and iterating $v_{k+1} = \mathrm{pred}(v_k)$ yields an infinite sequence in $S$ with a non-empty directed path $v_j \leadsto v_i$ whenever $i < j$. By the finite Pigeonhole Principle on `Fin n` applied to $\{v_0, \dots, v_n\}$, there exist $0 \le i < j \le n$ with $v_i = v_j$, producing a directed cycle $v_i \leadsto v_i$ and contradicting acyclicity.

3. **Kahn's Iterative Source-Peeling (`kahn_peel`, `topoOrder_of_isDAG`):**
   By induction on the cardinality $m = |S|$ of the active vertex subset $S \subseteq V$:
   - If $m = 0$, the vacuous partial ordering satisfies all invariants.
   - If $m = m' + 1$, apply `exists_source_of_dag` to obtain a source $v_0 \in S$ (no edge $u \to v_0$ with $u \in S$). Assign $\mathrm{pos}(v_0) = n - (m' + 1)$ and recurse on $S' = S \setminus \{v_0\}$ (which has cardinality $m'$), obtaining positions in $[n - m', n)$ for $S'$.
   - Every vertex in $S'$ receives a position strictly greater than $\mathrm{pos}(v_0)$, preserving injectivity. For any edge $u \to v$ inside $S$: $u = v = v_0$ is impossible by acyclicity; $v = v_0$ is impossible because $v_0$ is a source in $S$; $u = v_0, v \in S'$ gives $\mathrm{pos}(u) = n - m < n - m' \le \mathrm{pos}(v)$; and $u, v \in S'$ follows from the induction hypothesis.
   Applying this to $S = V$ ($|V| = n$) yields a full topological ordering of $G$.

4. **Bijectivity (`topoOrder_bijective`):**
   Any injective map `Fin n → Fin n` is automatically surjective by the Pigeonhole Principle (`fin_surjective_of_injective`), so `pos` is a permutation of `Fin n`.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Finite directed graph on `Fin n` | `Algorithms.TopologicalSortDAG.DiGraph` |
| Non-empty directed walk | `Algorithms.TopologicalSortDAG.NonEmptyPath` |
| Directed cycle / DAG predicates | `Algorithms.TopologicalSortDAG.HasCycle`, `IsDAG` |
| Topological ordering | `Algorithms.TopologicalSortDAG.IsTopoOrder` |
| Finite Pigeonhole Principle | `Algorithms.TopologicalSortDAG.pigeonhole` |
| Source existence in DAG subsets | `Algorithms.TopologicalSortDAG.exists_source_of_dag` |
| Topological ordering $\implies$ DAG | `Algorithms.TopologicalSortDAG.isDAG_of_topoOrder` |
| DAG $\implies$ Topological ordering (Kahn) | `Algorithms.TopologicalSortDAG.topoOrder_of_isDAG` |
| Full iff characterization | `Algorithms.TopologicalSortDAG.dag_iff_topoOrder` |
| Bijectivity of topological orderings | `Algorithms.TopologicalSortDAG.topoOrder_bijective` |
