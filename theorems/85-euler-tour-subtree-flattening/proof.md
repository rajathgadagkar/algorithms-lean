# Theorem 85: Tree Euler Tour Flattening & Subtree-Interval Bijection

## Historical Context

The **Euler tour technique** for rooted trees, introduced by **Robert E. Tarjan and Uzi Vishkin** (1984, *"Finding Biconnected Components and Computing Tree Functions in Logarithmic Parallel Time"*, *FOCS 1984*, pp. 12–20; *SIAM J. Comput.* 14(4):862–874, 1985), linearizes any rooted tree into a flat sequence via depth-first traversal so that every subtree corresponds to a contiguous range $[\mathrm{tin}(u), \mathrm{tout}(u)]$. This reduction is the backbone of subtree range queries and updates using Fenwick trees and segment trees, as well as $O(1)$-time ancestor testing via DFS parenthesis nesting.

---

## Theorem Statement

Let $t : \mathrm{Tree}\ \alpha$ be a finite rooted rose tree with unique node identifiers (`t.nodes.Nodup`, where `t.nodes` is the preorder list of nodes and `t.size := t.nodes.length`). Let `eulerTour t` run DFS from clock $0$, assigning each node $u$ its entry timestamp $\mathrm{tin}\ t\ u$ and inclusive exit timestamp $\mathrm{tout}\ t\ u = \mathrm{tin}\ t\ u + |T_u| - 1$. Define `SubtreeOf s t` inductively and `InSubtree t u v` $:\iff \exists s,\ \mathrm{SubtreeOf}\ s\ t \land s.\mathrm{root} = u \land v \in s.\mathrm{nodes}$.

1. **Entry $\le$ Exit (`tin_le_tout`):**
   For every node $u \in t.\mathrm{nodes}$,
   $$\mathrm{tin}\ t\ u \le \mathrm{tout}\ t\ u.$$
2. **Interval Size Equals Subtree Size (`interval_size_eq_subtree_size`):**
   For every subtree $s$ of $t$ with root $u = s.\mathrm{root}$,
   $$\mathrm{tout}\ t\ u - \mathrm{tin}\ t\ u + 1 = s.\mathrm{size}.$$
3. **Parenthesis Nesting (`euler_parenthesis_nesting`):**
   For any two nodes $u, v \in t.\mathrm{nodes}$, their intervals $[\mathrm{tin}\ t\ u, \mathrm{tout}\ t\ u]$ and $[\mathrm{tin}\ t\ v, \mathrm{tout}\ t\ v]$ are either strictly disjoint or nested:
   $$\mathrm{tout}\ t\ u < \mathrm{tin}\ t\ v \;\lor\; \mathrm{tout}\ t\ v < \mathrm{tin}\ t\ u \;\lor\; (\mathrm{tin}\ t\ u \le \mathrm{tin}\ t\ v \land \mathrm{tout}\ t\ v \le \mathrm{tout}\ t\ u) \;\lor\; (\mathrm{tin}\ t\ v \le \mathrm{tin}\ t\ u \land \mathrm{tout}\ t\ u \le \mathrm{tout}\ t\ v).$$
4. **Subtree-Interval Bijection (`inSubtree_iff_interval`, `inSubtree_iff_tin_in_range`):**
   For any two nodes $u, v \in t.\mathrm{nodes}$,
   $$\mathrm{InSubtree}\ t\ u\ v \;\iff\; \mathrm{tin}\ t\ u \le \mathrm{tin}\ t\ v \;\wedge\; \mathrm{tout}\ t\ v \le \mathrm{tout}\ t\ u \;\iff\; \mathrm{tin}\ t\ u \le \mathrm{tin}\ t\ v \;\wedge\; \mathrm{tin}\ t\ v \le \mathrm{tout}\ t\ u.$$

---

## Proof Overview

- **Clock Accounting & Key Bijection (`eulerTourAux_keys_and_end`, `eulerTourAux_bounds`):** Mutual structural induction on `Tree α` and `List (Tree α)` shows that `eulerTourAux t clock` emits keys in exact preorder `t.nodes`, advances the clock to `clock + t.size`, and places every emitted entry `(u, a, b)` within `clock ≤ a ≤ b < clock + t.size`. Uniqueness of keys (`t.nodes.Nodup`) guarantees that `lookupInterval` recovers the exact `(a, b)` for every $u \in t.\mathrm{nodes}$ (`lookup_eulerTour_spec`), immediately yielding `tin_le_tout`.
- **Parenthesis Nesting (`eulerTourAux_parenthesis`):** By mutual structural induction, at `Tree.node r cs`, the root's interval `[clock, clock + t.size - 1]` encloses every child interval, while for a forest `t :: ts'`, all intervals in `t` lie strictly below `clock + t.size` and all intervals in `ts'` lie at or above `clock + t.size`, so cross-sibling intervals are strictly disjoint.
- **Subtree Slice & Uniqueness (`subtree_interval_spec`, `subtree_unique_of_nodup`):** Mutual induction proves that every subtree $s$ of $t$ occupies a contiguous timestamp slice `[c_s, c_s + s.size - 1]` with root entry `(s.root, c_s, c_s + s.size - 1)`, and every node $v$ outside $s$ has its timestamp strictly outside `[c_s, c_s + s.size - 1]` (using disjointness of sibling node lists from `t.nodes.Nodup`). Combining this with `subtree_unique_of_nodup` (each node ID $u$ roots a unique subtree of $t$) yields `interval_size_eq_subtree_size`, `inSubtree_iff_interval`, and `inSubtree_iff_tin_in_range`.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Finite rooted rose trees, preorder nodes, size, subtree relation | `Algorithms.EulerTourSubtreeFlattening.Tree`, `Tree.nodes`, `Tree.size`, `SubtreeOf`, `InSubtree` |
| DFS Euler tour & `(tin, tout)` lookup | `Algorithms.EulerTourSubtreeFlattening.eulerTourAux`, `eulerTour`, `tin`, `tout` |
| Entry $\le$ exit (`tin u ≤ tout u`) | `Algorithms.EulerTourSubtreeFlattening.tin_le_tout` |
| Interval size equals subtree size | `Algorithms.EulerTourSubtreeFlattening.interval_size_eq_subtree_size` |
| Parenthesis nesting (disjoint or nested intervals) | `Algorithms.EulerTourSubtreeFlattening.euler_parenthesis_nesting` |
| Subtree-interval bijection (`InSubtree ↔ [tin v, tout v] ⊆ [tin u, tout u]`) | `Algorithms.EulerTourSubtreeFlattening.inSubtree_iff_interval`, `inSubtree_iff_tin_in_range` |
