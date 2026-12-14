# Levenshtein Edit Distance: Metric Properties & DP Correctness

## Historical Context

Vladimir I. Levenshtein (1965) introduced edit distance in the context of binary codes capable of correcting deletions, insertions, and reversals. The Levenshtein distance between two strings is the minimum number of single-character insertions, deletions, and substitutions required to transform one string into the other.

In 1974, Robert A. Wagner and Michael J. Fischer published the classic $O(mn)$ dynamic programming algorithm for computing edit distance and reconstructing an optimal edit script. Beyond its foundational role in bioinformatics, spell checking, and diff utilities, Levenshtein distance defines a genuine metric on the set of all finite strings $\alpha^*$.

## Theorem Statement

Let $\alpha$ be a type with decidable equality. An *edit script* $s : \mathrm{EditScript}\ \alpha\ xs\ ys$ is a typed sequence of operations transforming $xs$ into $ys$:
- `nil`: transforms `[]` to `[]` (cost $0$);
- `match_ x`: matches equal heads $x$ (cost $0$);
- `sub x y`: substitutes $x$ with $y$ (cost $1$);
- `del x`: deletes $x$ from the source (cost $1$);
- `ins y`: inserts $y$ into the target (cost $1$).

Let `editDist xs ys` be the Wagner–Fischer dynamic programming recurrence:
$$\mathrm{editDist}([], ys) = |ys|, \qquad \mathrm{editDist}(xs, []) = |xs|,$$
$$\mathrm{editDist}(x :: xs, y :: ys) = \begin{cases} \mathrm{editDist}(xs, ys) & \text{if } x = y, \\ 1 + \min\bigl(\mathrm{editDist}(xs, ys),\, \mathrm{editDist}(xs, y :: ys),\, \mathrm{editDist}(x :: xs, ys)\bigr) & \text{if } x \neq y. \end{cases}$$

**Theorem (Levenshtein DP Exactness and Metric Axioms).** For all $xs, ys, zs \in \alpha^*$:
1. **DP Exactness (`editDist_exact`):** There is an explicit witness `editScript xs ys` of cost `editDist xs ys`, and every edit script $s : \mathrm{EditScript}\ \alpha\ xs\ ys$ satisfies $\mathrm{editDist}(xs, ys) \le \mathrm{cost}(s)$.
2. **Identity of Indiscernibles (`editDist_eq_zero_iff`):** $\mathrm{editDist}(xs, ys) = 0 \iff xs = ys$.
3. **Symmetry (`editDist_symm`):** $\mathrm{editDist}(xs, ys) = \mathrm{editDist}(ys, xs)$.
4. **Triangle Inequality (`editDist_triangle`):** $\mathrm{editDist}(xs, zs) \le \mathrm{editDist}(xs, ys) + \mathrm{editDist}(ys, zs)$.

## Proof Overview

1. **Witness Exactness (`editScript_cost`):** By well-founded induction on $|xs| + |ys|$, `editScript xs ys` follows the minimizing branch of `editDist` at each step, attaining exact cost `editDist xs ys`.
2. **One-Step Lipschitz Bounds (`editDist_cons_left_le`, `editDist_cons_right_le`, `editDist_le_cons_left`, `editDist_le_cons_right`, `editDist_cons_cons_le`):** By mutual well-founded induction on $|xs| + |ys|$, inserting or deleting a single head element on either side changes `editDist` by at most $1$.
3. **Lower Bound (`editDist_le_cost`):** By structural induction on any edit script $s : \mathrm{EditScript}\ \alpha\ xs\ ys$, each constructor (`match_`, `sub`, `del`, `ins`) corresponds directly to one of the one-step bounds, proving $\mathrm{editDist}(xs, ys) \le \mathrm{cost}(s)$.
4. **Metric Space Axioms via Edit Script Algebra:**
   - *Identity of indiscernibles:* `EditScript.id xs` has cost $0$ (giving $\mathrm{editDist}(xs, xs) = 0$); conversely, any cost-$0$ script consists exclusively of `nil` and `match_`, forcing $xs = ys$ (`EditScript.eq_of_cost_zero`).
   - *Symmetry:* `EditScript.inv` reverses every script (swapping `del` and `ins`, reversing `sub`) with identical cost (`EditScript.inv_cost`), giving $\mathrm{editDist}(ys, xs) \le \mathrm{editDist}(xs, ys)$ and symmetrically.
   - *Triangle inequality:* `EditScript.comp` composes any $s_1 : xs \to ys$ and $s_2 : ys \to zs$ by well-founded recursion on `s1.size + s2.size` with subadditive cost `(s1.comp s2).cost ≤ s1.cost + s2.cost` (`EditScript.comp_cost_le`). Applying this to the optimal witnesses for $(xs, ys)$ and $(ys, zs)$ yields the triangle inequality immediately.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Typed edit scripts $xs \to ys$ | `Algorithms.EditDistanceLevenshtein.EditScript` |
| Script cost and size | `EditScript.cost`, `EditScript.size` |
| Identity, inverse, and composition of scripts | `EditScript.id`, `EditScript.inv`, `EditScript.comp` |
| Subadditivity of script composition | `EditScript.comp_cost_le` |
| Wagner–Fischer DP recurrence | `Algorithms.EditDistanceLevenshtein.editDist` |
| Constructive optimal script witness | `Algorithms.EditDistanceLevenshtein.editScript` |
| Exactness (witness + lower bound) | `Algorithms.EditDistanceLevenshtein.editDist_exact` |
| Identity of indiscernibles | `Algorithms.EditDistanceLevenshtein.editDist_eq_zero_iff` |
| Symmetry | `Algorithms.EditDistanceLevenshtein.editDist_symm` |
| Triangle inequality | `Algorithms.EditDistanceLevenshtein.editDist_triangle` |
