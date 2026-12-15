# Fast Matrix Exponentiation & Fast-Doubling Fibonacci ($O(\log n)$)

## Historical Context

The $2 \times 2$ Fibonacci $Q$-matrix $Q = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ and its determinant identity $F_{n+2} F_n - F_{n+1}^2 = (-1)^{n+1}$ (discovered by Giovanni Domenico Cassini in 1680) transform the linear recurrence $F_{n+2} = F_{n+1} + F_n$ into matrix powering. Combining binary exponentiation with the resulting doubling identities yields Edsger W. Dijkstra's 1978 fast-doubling algorithm (EWD 654), which computes $(F_n, F_{n+1})$ in $O(\log n)$ arithmetic steps.

## Theorem Statement

Let `fib : Nat → Nat` be the Fibonacci sequence ($F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_{n+1} + F_n$), let `Mat2` represent $2 \times 2$ integer matrices with multiplication `matMul`, determinant `det`, linear power `matPow`, and binary exponentiation `matPowFast`. Let `matQ = ⟨1, 1, 1, 0⟩`, let `fastFib n` be Dijkstra's fast-doubling algorithm, and let `fastFibSteps n` and `bitLength n` denote its recursion step count and the binary bit-length of $n$.

**Theorem (Fast Fibonacci via Matrix Exponentiation & Fast Doubling).** For all $M \in \mathbb{Z}^{2 \times 2}$ and $n \in \mathbb{N}$:
1. *(Binary Matrix Exponentiation, `matPowFast_eq_matPow`)* `matPowFast M n = matPow M n`.
2. *(Q-Matrix Theorem, `qMatrix_theorem`)*
   $$Q^{n+1} = \begin{pmatrix} F_{n+2} & F_{n+1} \\ F_{n+1} & F_n \end{pmatrix}.$$
3. *(Cassini's Identity, `cassini_identity`)*
   $$F_{n+2} F_n - F_{n+1}^2 = (-1)^{n+1}.$$
4. *(Fast-Doubling Correctness & Logarithmic Step Bound, `fastFib_correct`, `fastFibSteps_le`)*
   $$\mathrm{fastFib}(n) = (F_n, F_{n+1}) \qquad\text{and}\qquad \mathrm{fastFibSteps}(n) \le \mathrm{bitLength}(n) + 1.$$

## Proof Overview

1. **Matrix Monoid & Binary Exponentiation (`matMul_assoc`, `matPow_add`, `matPowFast_eq_matPow`):** Associativity and identity laws of `matMul` establish $M^{m+n} = M^m M^n$, from which well-founded induction on $n$ proves `matPowFast M n = matPow M n` by splitting on the parity of $n$.
2. **Q-Matrix & Cassini's Identity (`det_matMul`, `det_matPow`, `qMatrix_theorem`, `cassini_identity`):** Induction on $n$ verifies $Q^{n+1} = \begin{pmatrix} F_{n+2} & F_{n+1} \\ F_{n+1} & F_n \end{pmatrix}$. Direct algebraic expansion proves $\det(MN) = \det(M)\det(N)$, hence $\det(Q^{n+1}) = (\det Q)^{n+1} = (-1)^{n+1}$, yielding Cassini's identity.
3. **Doubling Identities & Fast-Doubling Correctness (`fib_add`, `fib_two_mul`, `fib_two_mul_add_one`, `fastFib_correct`):** Simultaneous induction on $t$ proves the addition formula $F_{m+n+1} = F_{m+1} F_{n+1} + F_m F_n$. Specializing to $(k, k)$ and $(k-1, k)$ gives $F_{2k+1} = F_k^2 + F_{k+1}^2$ and $F_{2k} = F_k (2 F_{k+1} - F_k)$. Well-founded induction on $n$ then verifies `fastFib n = (fib n, fib (n + 1))`.
4. **Logarithmic Step Bound (`fastFibSteps_eq`, `fastFibSteps_le`):** Well-founded induction on $n$ proves exact equality `fastFibSteps n = bitLength n + 1`, giving the $O(\log n)$ step bound.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.FastFibonacciMatrixDoubling`) |
|---|---|
| Fibonacci sequence $F_n$ | `fib` |
| $2 \times 2$ integer matrices, identity, $Q$-matrix, multiplication, determinant | `Mat2`, `matId`, `matQ`, `matMul`, `det` |
| Linear & binary matrix exponentiation | `matPow`, `matPowFast`, `matPowFast_eq_matPow` |
| Determinant multiplicativity $\det(MN) = \det(M)\det(N)$ | `det_matMul`, `det_matPow` |
| Main Theorem 1: Q-Matrix Theorem | `qMatrix_theorem` |
| Main Theorem 2: Cassini's Identity | `cassini_identity` |
| Dijkstra's fast-doubling algorithm | `fastFib`, `fastFib_correct` |
| Recursion step count & binary bit-length | `fastFibSteps`, `bitLength`, `fastFibSteps_eq`, `fastFibSteps_le` |
