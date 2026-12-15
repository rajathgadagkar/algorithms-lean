# Linear Programming: Weak Duality & Complementary Slackness

## Historical Context

Linear programming duality was formulated in 1947 by John von Neumann in response to George Dantzig's simplex method, and developed systematically by David Gale, Harold W. Kuhn, and Albert W. Tucker in 1951. **Weak Duality** establishes that the objective value of any primal-feasible solution is bounded above by the objective value of any dual-feasible solution, immediately yielding a certificate of global optimality whenever the two values coincide. **Complementary Slackness** characterizes zero duality gap purely in terms of orthogonality between primal variables and dual slacks (and dual variables and primal slacks), forming the structural foundation of primal-dual algorithms in combinatorial optimization.

## Theorem Statement

Let $A \in \mathbb{Z}^{m \times n}$ (`Mat m n`), $b \in \mathbb{Z}^m$ (`Vec m`), and $c \in \mathbb{Z}^n$ (`Vec n`). (Because all duality identities are homogeneous bilinear relations, any rational LP over $\mathbb{Q}$ reduces identically to $\mathbb{Z}$ by clearing denominators.) Consider the standard primal-dual pair:
- **Primal LP (`PrimalFeasible A b x`):** maximize $c^\top x$ subject to $Ax \le b$ and $x \ge 0$;
- **Dual LP (`DualFeasible A c y`):** minimize $b^\top y$ subject to $A^\top y \ge c$ and $y \ge 0$.

**Theorem (LP Weak Duality, Optimality Certificate, and Complementary Slackness).** For every primal-feasible $x \in \mathbb{Z}^n$ and dual-feasible $y \in \mathbb{Z}^m$:
1. *(Weak Duality)* $c^\top x \le b^\top y$.
2. *(Optimality Certificate)* If $c^\top x = b^\top y$, then $x$ is primal-optimal (`PrimalOptimal A b c x`) and $y$ is dual-optimal (`DualOptimal A b c y`).
3. *(Complementary Slackness)* $c^\top x = b^\top y$ if and only if
   $$\forall j \in \mathrm{Fin}\,n,\; x_j \bigl((A^\top y)_j - c_j\bigr) = 0 \qquad\text{and}\qquad \forall i \in \mathrm{Fin}\,m,\; y_i \bigl(b_i - (Ax)_i\bigr) = 0.$$

## Proof Overview

1. **Bilinear Transpose Identity (`bilinear_transpose`):** Using distributivity of multiplication over finite sums (`sumFin_mul_left`) and double-sum commutation (`sumFin_comm`), we prove $y^\top (Ax) = x^\top (A^\top y)$.
2. **Exact Duality Gap Decomposition (`duality_gap_decomp`):** Expanding both slack sums and canceling $y^\top (Ax) = x^\top (A^\top y)$ gives the exact identity
   $$b^\top y - c^\top x = \sum_{i} y_i \bigl(b_i - (Ax)_i\bigr) + \sum_{j} x_j \bigl((A^\top y)_j - c_j\bigr).$$
3. **Weak Duality (`lp_weak_duality`) & Optimality Certificate (`lp_optimality_certificate`):** Feasibility guarantees $y_i \ge 0$, $b_i - (Ax)_i \ge 0$, $x_j \ge 0$, and $(A^\top y)_j - c_j \ge 0$, so every summand is non-negative (`sumFin_nonneg`), giving $b^\top y - c^\top x \ge 0$. If $c^\top x = b^\top y$, applying weak duality against arbitrary feasible $x'$ and $y'$ yields $c^\top x' \le b^\top y = c^\top x$ and $b^\top y = c^\top x \le b^\top y'$.
4. **Complementary Slackness (`lp_complementary_slackness`):** A finite sum of non-negative integers vanishes if and only if every term vanishes (`sumFin_eq_zero_iff`). Applying this to both non-negative sums in `duality_gap_decomp` gives the exact equivalence.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.LPDuality`) |
|---|---|
| Finite integer sum over `Fin n` | `sumFin`, `sumFin_comm`, `sumFin_nonneg`, `sumFin_eq_zero_iff` |
| Integer vectors, matrices, inner product | `Vec`, `Mat`, `dot`, `matVec`, `matTVec` |
| Primal and dual feasibility & optimality | `PrimalFeasible`, `DualFeasible`, `PrimalOptimal`, `DualOptimal` |
| Complementary slackness predicate | `ComplementarySlackness` |
| Bilinear transpose identity $y^\top(Ax) = x^\top(A^\top y)$ | `bilinear_transpose` |
| Exact duality gap decomposition | `duality_gap_decomp` |
| (1) LP Weak Duality | `lp_weak_duality` |
| (2) Optimality Certificate | `lp_optimality_certificate` |
| (3) Complementary Slackness Theorem | `lp_complementary_slackness` |
