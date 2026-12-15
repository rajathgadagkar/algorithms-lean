# Theorem 84: Lowest Common Ancestor (LCA) & Binary Lifting Jump Pointers

## Historical Context

The **Lowest Common Ancestor (LCA)** problem on rooted trees asks, given two nodes $u$ and $v$, for the deepest node $l$ that is an ancestor of both $u$ and $v$. Following the foundational work of Harel and Tarjan (1984) and Schieber and Vishkin (1988), **Michael A. Bender and Martin Farach-Colton** (2000, *"The LCA Problem Revisited"*, *LATIN 2000*, LNCS 1776:88–94) popularized simple, practical preprocessing techniques for tree queries. Among these, **binary lifting** (power-of-two jump pointers `up[k][v] = parent^[2^k](v)`) achieves $O(n \log n)$ preprocessing and $O(\log n)$ time per level-ancestor (`liftBy`) and LCA (`lcaLift`) query via binary decomposition of depths and top-down logarithmic descent.

---

## Theorem Statement

Let $T : \mathrm{RootedTree}\ n$ be a rooted tree on $\mathrm{Fin}\ n$ with root $\mathrm{root}$, parent map $\mathrm{parent}$ satisfying $\mathrm{parent}(\mathrm{root}) = \mathrm{root}$, and depth map $\mathrm{depth}$ satisfying $\mathrm{depth}(\mathrm{root}) = 0$ and $\forall v \ne \mathrm{root},\ \mathrm{depth}(\mathrm{parent}\ v) + 1 = \mathrm{depth}\ v$. Define `iterParent T k v` $= \mathrm{parent}^{[k]}(v)$, `IsAnc T a v` $:\iff \exists k,\ \mathrm{parent}^{[k]}(v) = a$, and
$$\mathrm{IsLCA}\ T\ l\ u\ v :\iff \mathrm{IsAnc}\ T\ l\ u \;\wedge\; \mathrm{IsAnc}\ T\ l\ v \;\wedge\; \forall c,\ \mathrm{IsAnc}\ T\ c\ u \to \mathrm{IsAnc}\ T\ c\ v \to \mathrm{IsAnc}\ T\ c\ l.$$
Define the binary lifting jump table `up T 0 v = T.parent v`, `up T (k + 1) v = up T k (up T k v)`, the arbitrary-distance binary lift `liftBy T d v`, the jump counter `liftJumps d`, the binary bit-length `bitLength d`, and the binary-lifting LCA algorithm `lcaLift T u v`.

1. **Power-of-Two Jump Table Identity (`up_eq_iterParent`):**
   $$\forall k \in \mathbb{N},\ \forall v \in \mathrm{Fin}\ n,\quad \mathrm{up}\ T\ k\ v = \mathrm{parent}^{[2^k]}(v).$$
2. **Arbitrary-Distance Binary Lifting & Jump Bound (`liftBy_eq_iterParent`, `liftJumps_le_bitLength`):**
   $$\forall d \in \mathbb{N},\ \forall v \in \mathrm{Fin}\ n,\quad \mathrm{liftBy}\ T\ d\ v = \mathrm{parent}^{[d]}(v) \quad \text{and} \quad \mathrm{liftJumps}\ d \le \mathrm{bitLength}\ d.$$
3. **Binary-Lifting LCA Correctness (`lcaLift_isLCA`, `IsLCA.unique`):**
   $$\forall u, v \in \mathrm{Fin}\ n,\quad \mathrm{IsLCA}\ T\ (\mathrm{lcaLift}\ T\ u\ v)\ u\ v,$$
   and the LCA is uniquely determined.

---

## Proof Overview

- **Depth & Ancestor Algebra (`depth_iterParent`, `IsAnc.eq_iterParent_sub`, `IsAnc.of_anc_same_depth_le`):** Induction on $k$ shows $\mathrm{depth}(\mathrm{parent}^{[k]}(v)) = \mathrm{depth}(v) - k$ and $\mathrm{parent}^{[k]}(v) = \mathrm{root}$ for all $k \ge \mathrm{depth}(v)$. Hence any ancestor $a$ of $v$ satisfies $\mathrm{parent}^{[\mathrm{depth}(v) - \mathrm{depth}(a)]}(v) = a$, which implies that ancestors of a common node $v$ are linearly ordered by depth.
- **Jump Table & Binary Lift (`up_eq_iterParent`, `liftByAux_eq_iterParent`, `liftJumps_le_bitLength`):** Induction on $k$ composes $\mathrm{parent}^{[2^k]} \circ \mathrm{parent}^{[2^k]} = \mathrm{parent}^{[2^{k+1}]}$. Strong induction on $d$ proves $\mathrm{liftByAux}\ T\ k\ d\ v = \mathrm{parent}^{[d \cdot 2^k]}(v)$ by splitting on parity $d \bmod 2$; setting $k = 0$ yields `liftBy_eq_iterParent`, and each recursive bit step performs at most one jump, bounding `liftJumps d ≤ bitLength d`.
- **Logarithmic Descent Invariant (`lcaDescent_isLCA`):** After equalizing depths with `liftBy` (which preserves the set of common ancestors), if $u' = v'$ then $u'$ is immediately the LCA. Otherwise $u' \ne v'$ at equal depth $D < 2^{\mathrm{bitLength}(D)}$, so $\mathrm{parent}^{[2^K]}(u') = \mathrm{root} = \mathrm{parent}^{[2^K]}(v')$. By induction on $k$, `lcaDescent T k u v` maintains the invariant: $\mathrm{depth}(u) = \mathrm{depth}(v)$, $u \ne v$, and $\mathrm{parent}^{[2^k]}(u) = \mathrm{parent}^{[2^k]}(v)$. At step $k + 1$, if `up T k u ≠ up T k v`, any common ancestor $c$ of $(u, v)$ must have depth $\le \mathrm{depth}(\mathrm{up}\ T\ k\ u)$ (otherwise taking steps from $c$ would force `up T k u = up T k v`), so jumping both pointers preserves all common ancestors while halving the meeting horizon to $2^k$. At $k = 0$, $\mathrm{parent}(u) = \mathrm{parent}(v)$ is a common ancestor strictly above $u \ne v$ and below every other common ancestor, establishing `IsLCA`.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Rooted tree on `Fin n` & iterated parent `parent^[k]` | `Algorithms.LCABinaryLifting.RootedTree`, `iterParent` |
| Ancestor & LCA predicates and uniqueness | `Algorithms.LCABinaryLifting.IsAnc`, `IsLCA`, `IsLCA.unique` |
| Binary lifting jump table `up` & identity `up k v = parent^[2^k] v` | `Algorithms.LCABinaryLifting.up`, `up_eq_iterParent` |
| Arbitrary lift `liftBy`, `bitLength`, `liftJumps` & bounds | `Algorithms.LCABinaryLifting.liftBy`, `liftBy_eq_iterParent`, `bitLength`, `liftJumps_le_bitLength` |
| Descending phase invariant & full `lcaLift` correctness | `Algorithms.LCABinaryLifting.lcaDescent`, `lcaDescent_isLCA`, `lcaLift`, `lcaLift_isLCA` |
