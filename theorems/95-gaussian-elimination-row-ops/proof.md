# Gaussian Elimination: Row-Operation Invariance & Back-Substitution

## Historical Context

Carl Friedrich Gauss formulated systematic row elimination and back-substitution in 1809 (*Theoria Motus Corporum Coelestium*) while computing the orbit of the asteroid Ceres, building on the ancient *fangcheng* elimination array in the Chinese *Nine Chapters on the Mathematical Art* (c. 1st century CE). The mathematical correctness of Gaussian elimination rests on two foundational pillars: (1) every valid elementary row operation (row swap, nonzero row scaling, and adding a multiple of one row to a distinct row) preserves the exact solution set of a linear system $Ax = b$, and (2) once a square system is reduced to upper-triangular form with nonzero diagonal pivots, back-substitution computes its unique exact solution.

## Theorem Statement

Construct the exact rational field $\mathbb{Q}$ (`Rat`) from raw fractions `RatRaw := (num : Int, den : Nat, 0 < den)` modulo cross-multiplication equivalence (`ratSetoid`), equipped with exact field operations `+`, `-`, `*`, and multiplicative inverse `Rat.inv`. For $m, n \in \mathbb{N}$, let `Vec n := Fin n → Rat`, `Mat m n := Fin m → Fin n → Rat`, `dot u v` be the inner product $\sum_{j=0}^{n-1} u_j v_j$, and `Solves A b x` denote $\forall i : \mathrm{Fin}\,m,\; \langle A_i, x \rangle = b_i$.

**Theorem (Row-Operation Invariance & Upper-Triangular Back-Substitution).**
1. *(Elementary Row-Operation Invariance)* For every $A \in \mathbb{Q}^{m \times n}$, $b \in \mathbb{Q}^m$, and $x \in \mathbb{Q}^n$:
   - *(Row Swap, `swapRows_preserves_solves`)* `Solves (swapMat A r₁ r₂) (swapVec b r₁ r₂) x ↔ Solves A b x`.
   - *(Row Scaling, `scaleRow_preserves_solves`)* For $c \neq 0$, `Solves (scaleMat A r c) (scaleVec b r c) x ↔ Solves A b x`.
   - *(Row Combination, `addScaledRow_preserves_solves`)* For $\mathrm{dst} \neq \mathrm{src}$ and any $c \in \mathbb{Q}$, `Solves (addScaledMat A dst src c) (addScaledVec b dst src c) x ↔ Solves A b x`.
   - *(Multi-Step Invariance, `applyRowOps_preserves_solves`)* Any finite list `ops : List (RowOp m)` of valid elementary row operations preserves `{ x | Solves A b x }`.
2. *(Back-Substitution Correctness & Uniqueness, `backSubst_solves`, `backSubst_unique`)* For any upper-triangular $A \in \mathbb{Q}^{n \times n}$ (`IsUpperTriangular A`) with nonzero diagonal entries (`NonzeroDiag A`) and any $b \in \mathbb{Q}^n$:
   $$\mathrm{Solves}\;A\;b\;(\mathrm{backSubst}\;A\;b) \qquad\text{and}\qquad \forall x \in \mathbb{Q}^n,\; \mathrm{Solves}\;A\;b\;x \implies x = \mathrm{backSubst}\;A\;b.$$
3. *(End-to-End Gaussian Elimination, `gaussian_elimination_correct`)* If a sequence `ops` of valid elementary row operations reduces $(A, b)$ to an upper-triangular system $(U, c)$ with nonzero diagonal entries, then `backSubst U c` is the unique exact solution to $A x = b$.

## Proof Overview

1. **Exact Rational Field (`RatRaw`, `ratSetoid`, `Rat`):** Cross-multiplication `a.num * b.den = b.num * a.den` is verified to be an equivalence relation (`ratRaw_equiv_refl`, `ratRaw_equiv_symm`, `ratRaw_equiv_trans`), and addition, negation, multiplication, and sign-normalized inversion are lifted via `Quotient.lift`/`Quotient.lift₂`. We prove all field axioms including `Rat.mul_inv_cancel`, `Rat.mul_left_cancel`, and `Rat.add_right_cancel`.
2. **Tail-Indexed Finite Sums (`sumFrom`):** Defining `sumFrom n f k` as $\sum_{j=k}^{n-1} f(j)$ gives both `dot u v = sumFrom n (fun j => u j * v j) 0` and clean linearity (`sumFrom_add`, `sumFrom_mul_left`) as well as zero-prefix skipping (`sumFrom_eq_of_zero_prefix`).
3. **Row-Operation Invariance (`swapRows_preserves_solves`, `scaleRow_preserves_solves`, `addScaledRow_preserves_solves`, `applyRowOps_preserves_solves`):** Row swap permutes the equations; row scaling factors $c$ out of `dot` and cancels via `Rat.mul_left_cancel`; row combination distributes `dot` over `A dst + c * A src`, substitutes the unchanged equation for `src`, and cancels via `Rat.add_right_cancel`. Structural induction on `ops : List (RowOp m)` composes the equivalences.
4. **Upper-Triangular Back-Substitution & Uniqueness (`backSubstDown_spec`, `backSubst_solves`, `backSubst_unique`):** For upper-triangular $A$, `upper_tri_dot` decomposes $\langle A_i, x \rangle = A_{ii} x_i + \sum_{j=i+1}^{n-1} A_{ij} x_j$. The structurally recursive bottom-up loop `backSubstDown` maintains the invariant that all rows $r \ge k$ are satisfied without altering entries $> k$; setting $x_i = (b_i - \sum_{j>i} A_{ij} x_j) \cdot A_{ii}^{-1}$ satisfies row $i$ while preserving all rows $> i$. Uniqueness follows by backward induction (`upper_tri_unique_aux`) from $i = n - 1$ down to $0$, canceling $A_{ii} \neq 0$ at each step.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.GaussianElimination`) |
|---|---|
| Raw fractions & cross-multiplication quotient $\mathbb{Q}$ | `RatRaw`, `RatRaw.equiv`, `ratSetoid`, `Rat` |
| Rational field operations & cancellation | `Rat.add`, `Rat.neg`, `Rat.sub`, `Rat.mul`, `Rat.inv`, `Rat.mul_inv_cancel`, `Rat.mul_left_cancel`, `Rat.add_right_cancel` |
| Vectors, matrices, tail sum, dot product, linear system | `Vec`, `Mat`, `sumFrom`, `dot`, `Solves` |
| Elementary row operations | `swapMat`, `swapVec`, `scaleMat`, `scaleVec`, `addScaledMat`, `addScaledVec`, `RowOp`, `applyRowOp`, `applyRowOps` |
| Main Theorems 1a–1d: Row-operation invariance | `swapRows_preserves_solves`, `scaleRow_preserves_solves`, `addScaledRow_preserves_solves`, `applyRowOps_preserves_solves` |
| Upper-triangular & nonzero-diagonal predicates | `IsUpperTriangular`, `NonzeroDiag` |
| Back-substitution algorithm | `vecUpdate`, `backSubstDown`, `backSubst` |
| Main Theorems 2a–2b: Back-substitution correctness & uniqueness | `backSubst_solves`, `backSubst_unique` |
| Main Theorem 3: End-to-end Gaussian elimination correctness | `gaussian_elimination_correct` |
