# Exponentiation by Squaring: Correctness & $O(\log n)$ Multiplication Bound

## Historical Context

Exponentiation by squaring (also called binary exponentiation) is one of the earliest fast algorithms in mathematical history: its first recorded description appears in Pingala's *Chandaḥśāstra* (~200 BCE) for computing powers of $2$ in Sanskrit prosody, and it was later generalized in Indian, Islamic, and medieval European mathematics before being systematically analyzed by Donald Knuth in *The Art of Computer Programming*, Vol. 2 (Section 4.6.3). Its modular counterpart—repeated squaring with modular reduction at every step—is the computational backbone of modern public-key cryptography (Diffie–Hellman key exchange, RSA encryption/signatures, Miller–Rabin primality testing, and elliptic-curve scalar multiplication).

## Theorem Statement

Let `fastPow a n`, `fastPowIter a n`, and `modPow a n m` denote recursive, tail-recursive (iterative), and modular binary exponentiation on $a, n, m \in \mathbb{N}$, and let `fastPowMults n` and `bitLength n` denote the exact multiplication counter and binary bit-length of $n$. Then:

1. **Exactness of Recursive & Iterative Exponentiation (`fastPow_correct`, `fastPowIter_correct`):** For all $a, n \in \mathbb{N}$,
   $$\mathrm{fastPow}(a, n) = a^n \qquad \text{and} \qquad \mathrm{fastPowIter}(a, n) = a^n.$$
2. **Exactness of Modular Exponentiation (`modPow_correct`):** For all $a, n, m \in \mathbb{N}$,
   $$\mathrm{modPow}(a, n, m) = a^n \bmod m.$$
3. **Logarithmic Multiplication Bound (`fastPowMults_le_two_bitLength`, `two_pow_bitLength_pred_le`, `fastPow_log_bound`):** For all $n \in \mathbb{N}$,
   $$\mathrm{fastPowMults}(n) \le 2 \cdot \mathrm{bitLength}(n),$$
   and for every $n \ge 1$,
   $$2^{\mathrm{bitLength}(n) - 1} \le n < 2^{\mathrm{bitLength}(n)},$$
   establishing $\mathrm{bitLength}(n) = \lfloor \log_2 n \rfloor + 1$ and $\mathrm{fastPowMults}(n) \le 2 \lfloor \log_2 n \rfloor + 2 = O(\log n)$.

## Proof Overview

All proofs proceed by well-founded induction on $n$ using $\lfloor n / 2 \rfloor < n$ for $n > 0$:
- **Recursive `fastPow`:** Writing $n = 2 \lfloor n / 2 \rfloor$ (even) or $n = 2 \lfloor n / 2 \rfloor + 1$ (odd) and applying $(a^k)^2 = a^{2k}$ directly yields $\mathrm{fastPow}(a, n) = a^n$.
- **Iterative `fastPowIter`:** We prove the loop invariant $\mathrm{fastPowAux}(\mathrm{acc}, b, n) = \mathrm{acc} \cdot b^n$ using $(b \cdot b)^k = b^{2k}$. Setting $\mathrm{acc} = 1, b = a$ gives $\mathrm{fastPowIter}(a, n) = a^n$.
- **Modular `modPow`:** Identical induction combined with `Nat.mul_mod` ($(x \bmod m)(y \bmod m) \bmod m = (xy) \bmod m$) shows intermediate reductions preserve exactness modulo $m$.
- **Complexity Bound:** Each recursive step halves $n$, increments `bitLength` by $1$, and adds at most $2$ multiplications (1 squaring + at most 1 multiply), giving $\mathrm{fastPowMults}(n) \le 2 \cdot \mathrm{bitLength}(n)$. Induction on $n$ verifies $2^{\mathrm{bitLength}(n) - 1} \le n < 2^{\mathrm{bitLength}(n)}$ for $n \ge 1$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.BinaryExponentiation`) |
|---|---|
| Recursive & iterative binary exponentiation | `fastPow`, `fastPowAux`, `fastPowIter` |
| Modular binary exponentiation | `modPow` |
| Multiplication counter & bit-length | `fastPowMults`, `bitLength` |
| Correctness of recursive, iterative, and modular algorithms | `fastPow_correct`, `fastPowAux_correct`, `fastPowIter_correct`, `modPow_correct` |
| $O(\log n)$ multiplication bound & bit-length characterization | `fastPowMults_le_two_bitLength`, `two_pow_bitLength_pred_le`, `lt_two_pow_bitLength`, `fastPow_log_bound` |
