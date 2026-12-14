# Strongly Connected Components & DAG Condensation

## Historical Context

Decomposing a directed graph into strongly connected components (SCCs) and contracting each component to a single vertex yields the **condensation DAG**, a foundational structural decomposition in graph theory and linear-time graph algorithms. Robert Tarjan (1972) gave the first linear-time single-pass DFS algorithm using lowlink values; S. Rao Kosaraju (1978, unpublished) and Micha Sharir (1981) independently discovered the elegant two-pass algorithm based on running DFS on $G$ and then on the transpose graph $G^\top$ in reverse post-order.

## Theorem Statement

Let $G = (V, E)$ be a directed graph on $V = \{0, \dots, n - 1\}$ (`Fin n`), let `Reach G u v` ($u \leadsto v$) denote directed reachability, and define mutual reachability `SameSCC G u v := Reach G u v ∧ Reach G v u`. Let $G^\top$ (`G.transpose`) denote the edge-reversed graph where $(u, v) \in E(G^\top) \iff (v, u) \in E(G)$.

**Theorem (Tarjan 1972, Kosaraju 1978, Sharir 1981).**
1. **Equivalence & Quotient (`sameSCC_equivalence`):** `SameSCC G` is an equivalence relation on $V$, partitioning $V$ into the quotient set `SCC G := Quotient (sccSetoid G)` of strongly connected components.
2. **Transpose Invariance (`transpose_reach_iff`, `transpose_sameSCC_iff`):** Reachability in $G^\top$ is the exact reverse of reachability in $G$ (`Reach G.transpose u v ↔ Reach G v u`), and $G$ and $G^\top$ have identical strongly connected components (`SameSCC G u v ↔ SameSCC G.transpose u v`).
3. **Condensation Reachability & Acyclicity (`condReach_iff_reach`, `condensation_acyclic`, `condensation_no_cycle`):** Define the condensation graph on `SCC G` by `CondEdge G C1 C2` iff $C_1 \neq C_2$ and some edge $(u, v) \in E$ connects $u \in C_1$ to $v \in C_2$. Then:
   - `CondReach G (sccOf G u) (sccOf G v) ↔ Reach G u v`;
   - `CondReach G` is antisymmetric (`CondReach G C1 C2 → CondReach G C2 C1 → C1 = C2`);
   - no condensation edge `CondEdge G C1 C2` can be completed to a cycle `CondReach G C2 C1` (so the condensation graph is a DAG).
4. **Kosaraju Extraction Property (`kosaraju_source_scc_transpose_reach`):** If $u$ belongs to a source SCC of $G$ (no incoming condensation edges), then the set of vertices reachable from $u$ in $G^\top$ is **precisely** $u$'s SCC (`Reach G.transpose u v ↔ SameSCC G u v`).

## Proof Overview

1. **Equivalence Relation:** Reflexivity, symmetry, and transitivity of `SameSCC G` follow directly from reflexivity and transitivity of `Reach G`.
2. **Transpose Invariance:** Induction on `Reach G.transpose u v` appends reversed edges at the end (`Reach.snoc`), proving `Reach G.transpose u v ↔ Reach G v u`, from which `SameSCC G u v ↔ SameSCC G.transpose u v` is immediate by swapping conjuncts.
3. **Condensation Reachability & Acyclicity:**
   - Lifting (`CondReach → Reach`): every condensation edge $C_1 \to C_2$ has a witness edge $(x, y)$ with $x \in C_1, y \in C_2$; since vertices in the same SCC are mutually reachable, any $a \in C_1$ reaches $x$, crosses $(x, y)$, and reaches any $b \in C_2$.
   - Projection (`Reach → CondReach`): along any directed path in $G$, steps within the same SCC collapse and steps between distinct SCCs become condensation edges.
   - Antisymmetry (`condensation_acyclic`): mutual condensation reachability lifts to mutual reachability in $G$, which by `Quotient.sound` equates the two SCCs. Hence no edge $C_1 \to C_2$ ($C_1 \neq C_2$) can have a return path $C_2 \leadsto C_1$.
4. **Kosaraju Extraction:** If $u$ lies in a source SCC of $G$ and $u \leadsto_{G^\top} v$, then $v \leadsto_G u$, projecting to `CondReach G [v] [u]`. Induction on this condensation path shows $[v] = [u]$ since $[u]$ has no incoming condensation edges.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Directed graph & transpose $G^\top$ | `Algorithms.KosarajuSCC.DiGraph`, `DiGraph.transpose` |
| Directed reachability & mutual reachability | `Algorithms.KosarajuSCC.Reach`, `SameSCC` |
| SCC equivalence relation & quotient | `sameSCC_equivalence`, `SCC`, `sccOf` |
| Transpose reachability & SCC invariance | `transpose_reach_iff`, `transpose_sameSCC_iff` |
| Condensation edge & reachability | `CondEdge`, `CondReach`, `condReach_iff_reach` |
| Condensation DAG acyclicity | `condensation_acyclic`, `condensation_no_cycle` |
| Cycle collapse into a single SCC | `condensation_cycle_collapse` |
| Kosaraju second-pass transpose extraction | `kosaraju_source_scc_transpose_reach` |
