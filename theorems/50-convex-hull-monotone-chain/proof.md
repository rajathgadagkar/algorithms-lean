# Theorem 50: 2D Convex Hull — Cross-Product Orientation & Andrew's Monotone Chain

## Historical Context

Computing the **2D convex hull** of a finite point set is the foundational problem of computational geometry. **Ronald L. Graham** (1972, *"An efficient algorithm for determining the convex hull of a finite planar set"*, *Information Processing Letters* 1(4):132–133) gave the first $O(n \log n)$ algorithm (**Graham scan**), sorting points by polar angle and maintaining a convex stack using 2D cross-product orientation tests. **A. M. Andrew** (1979, *"Another efficient algorithm for convex hulls in two dimensions"*, *Information Processing Letters* 9(5):216–219) streamlined the algorithm into the **Monotone Chain** method: sort points lexicographically by $(x, y)$ and build the lower and upper hulls separately using exact integer cross-product arithmetic—avoiding all floating-point or trigonometric operations.

---

## Theorem Statement

Let `Pt := Int × Int`, and define the signed 2D cross-product orientation of three points $a, b, c$ by
$$\mathrm{orient}(a, b, c) = (b_x - a_x)(c_y - a_y) - (b_y - a_y)(c_x - a_x).$$
Order points strictly lexicographically (`ptLt`), and define Andrew's Monotone Chain lower-hull builder `buildLowerHull pts` which scans `pts` left-to-right, popping the top of the stack while $\mathrm{orient}(u, w, p) \le 0$ and then pushing $p$.

1. **Orientation Algebraic Laws (`orient_antisymm`, `orient_cyclic`, `orient_translate`):**
   - Antisymmetry: $\mathrm{orient}(a, b, c) = -\mathrm{orient}(a, c, b)$.
   - Cyclic invariance: $\mathrm{orient}(a, b, c) = \mathrm{orient}(b, c, a)$.
   - Translation invariance: $\mathrm{orient}(a + t, b + t, c + t) = \mathrm{orient}(a, b, c)$.
2. **Convexity Invariant (`buildLowerHull_isLowerChain`):** For any strictly lexicographically sorted list `pts`, `buildLowerHull pts` is a strictly left-turning convex lower chain (`IsLowerChain`) whose vertices are a subset of `pts`.
3. **Envelope Containment (`buildLowerHull_envelope_containment`):** For every consecutive directed edge $(u, v)$ of `buildLowerHull pts` and every input point $p \in \mathrm{pts}$,
   $$\mathrm{orient}(u, v, p) \ge 0$$
   (no input point lies strictly below any lower-hull edge).

---

## Proof Overview

- **Exact 2D Integer Geometry:** All geometric lemmas are proved over `Int` via Cramer's 2D determinant identity, establishing:
  - *Convex chain transitivity* (`orient_trans_lex`): for $a < b < c < d$, $\mathrm{orient}(a,b,c) > 0$ and $\mathrm{orient}(b,c,d) > 0$ imply $\mathrm{orient}(a,b,d) > 0$ and $\mathrm{orient}(a,c,d) > 0$.
  - *Right-extension lemma* (`orient_right_ext`): if $a < b < p$, $q \le b$, $\mathrm{orient}(a,b,p) > 0$, and $\mathrm{orient}(a,b,q) \ge 0$, then $\mathrm{orient}(b,p,q) \ge 0$.
  - *Affine interpolation lemma* (`orient_interp`): for $b \le u < q \le w < p$, if $u, w$ lie on or above $b \to p$ and $q$ lies on or above $u \to w$, then $q$ lies on or above $b \to p$.
- **Inductive Stack Invariant (`StackInv`):** Maintaining a lower stack whose head is the rightmost processed point, whose bottom is the leftmost processed point, and whose every edge has all processed points on or above it, structural induction on `popLower` shows that popping non-left turns preserves `StackInv` and guarantees the newly appended edge $(b, p)$ lies on or below every previously processed point. Reversing the final stack yields the left-to-right convex lower hull.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Orientation Antisymmetry | `Algorithms.ConvexHullMonotoneChain.orient_antisymm` |
| Orientation Cyclic Symmetry | `Algorithms.ConvexHullMonotoneChain.orient_cyclic` |
| Orientation Translation Invariance | `Algorithms.ConvexHullMonotoneChain.orient_translate` |
| Convex Chain Transitivity | `Algorithms.ConvexHullMonotoneChain.orient_trans_lex` |
| Lower Hull Convexity Invariant | `Algorithms.ConvexHullMonotoneChain.buildLowerHull_isLowerChain` |
| Lower Hull Envelope Containment | `Algorithms.ConvexHullMonotoneChain.buildLowerHull_envelope_containment` |
