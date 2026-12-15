# Theorem 52: Strassen's Matrix Multiplication — 7-Product Identity & $O(n^{\log_2 7})$ Bound

## Historical Context

For over a century after Arthur Cayley formalized matrix multiplication (1858), it was widely believed that multiplying two $n \times n$ matrices required $\Omega(n^3)$ scalar multiplications. **Volker Strassen** (1969, *"Gaussian Elimination is not Optimal"*, *Numerische Mathematik* 13(4):354–356) shattered this barrier by showing that $2 \times 2$ block matrix multiplication can be computed using only **7** recursive block multiplications instead of **8**, yielding an $O(n^{\log_2 7}) \approx O(n^{2.807})$ algorithm and launching the entire field of algebraic complexity theory and fast matrix multiplication.

---

## Theorem Statement

Represent $2^k \times 2^k$ integer matrices inductively as quadtrees `Mat k` (`scalar : Int → Mat 0` and `block : Mat k → Mat k → Mat k → Mat k → Mat (k + 1)`), with pointwise addition `matAdd`, pointwise subtraction `matSub`, standard 8-product recursive block multiplication `matMul`, and Strassen's 7-product algorithm `strassen`. Let `strassenMults k` and `standardMults k` count scalar multiplications on $2^k \times 2^k$ matrices.

1. **Exact 7-Product Correctness (`strassen_correct`):** For every $k \in \mathbb{N}$ and all $A, B \in \mathrm{Mat}_k$,
   $$\mathrm{strassen}(A, B) = \mathrm{matMul}(A, B).$$
2. **Exact Multiplication Counts (`strassenMults_eq`, `standardMults_eq`):** For every $k \in \mathbb{N}$,
   $$\mathrm{strassenMults}(k) = 7^k, \qquad \mathrm{standardMults}(k) = 8^k.$$
3. **Strictly Sub-Cubic Bound (`strassen_subcubic`):** For every $k \ge 1$,
   $$7^k < 8^k,$$
   establishing that Strassen's algorithm uses strictly fewer scalar multiplications than standard $O(n^3)$ multiplication for all $n = 2^k \ge 2$.

---

## Proof Overview

- **Binary-Coordinate Evaluation & Additive Extensionality:** Define `eval : Mat k → Nat → Nat → Int` via binary bit-splitting on row/column indices, and prove extensionality `mat_ext` together with additivity homomorphisms `eval_add` and `eval_sub`.
- **Distributivity of `matMul`:** Prove left and right distributivity of `matMul` over `matAdd` and `matSub` (`matMul_add_left`, `matMul_add_right`, `matMul_sub_left`, `matMul_sub_right`) by induction on $k$, reducing block-level additive rearrangements to linear integer arithmetic via `mat_ext`.
- **7-Product Algebraic Cancellation:** In the inductive step $k + 1$ of `strassen_correct`, rewrite all seven recursive `strassen` calls to `matMul` via the induction hypothesis, expand all products by distributivity, and discharge all four output blocks ($C_{11}, C_{12}, C_{21}, C_{22}$) via `mat_ext`, `eval_add`, `eval_sub`, and linear cancellation.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Left Distributivity of Matrix Multiplication | `Algorithms.StrassenMatrixMultiplication.matMul_add_left` |
| Right Distributivity of Matrix Multiplication | `Algorithms.StrassenMatrixMultiplication.matMul_add_right` |
| Strassen 7-Product Exact Correctness | `Algorithms.StrassenMatrixMultiplication.strassen_correct` |
| Strassen Multiplication Count ($7^k$) | `Algorithms.StrassenMatrixMultiplication.strassenMults_eq` |
| Standard Multiplication Count ($8^k$) | `Algorithms.StrassenMatrixMultiplication.standardMults_eq` |
| Strictly Sub-Cubic Bound ($7^k < 8^k$ for $k \ge 1$) | `Algorithms.StrassenMatrixMultiplication.strassen_subcubic` |
