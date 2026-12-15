# Stein's Binary GCD Algorithm — Shift-Subtract Correctness

## Historical Context

Josef Stein published the binary greatest common divisor algorithm in 1967 (*Computational Problems Associated with Racah Algebra*, Journal of Computational Physics), though a remarkably similar method appeared in the ancient Chinese mathematical treatise *Nine Chapters on the Mathematical Art* (c. 1st century CE). Unlike Euclid's algorithm, which relies on integer division and remainders, Stein's algorithm replaces general division with parity tests, bit-shifts (halving and doubling), and subtraction—operations that execute in single cycles on binary hardware.

## Theorem Statement

Let `steinGcd : Nat → Nat → Nat` be defined recursively by:
- $\mathrm{steinGcd}(0, b) = b$ and $\mathrm{steinGcd}(a, 0) = a$;
- if both $a, b$ are even, $\mathrm{steinGcd}(a, b) = 2 \cdot \mathrm{steinGcd}(a/2, b/2)$;
- if $a$ is even and $b$ is odd, $\mathrm{steinGcd}(a, b) = \mathrm{steinGcd}(a/2, b)$;
- if $a$ is odd and $b$ is even, $\mathrm{steinGcd}(a, b) = \mathrm{steinGcd}(a, b/2)$;
- if both $a, b$ are odd with $a \le b$, $\mathrm{steinGcd}(a, b) = \mathrm{steinGcd}(a, (b - a)/2)$, and otherwise $\mathrm{steinGcd}((a - b)/2, b)$.

**Theorem (Stein's Binary GCD Correctness).** For all $a, b \in \mathbb{N}$:
1. *(Equivalence with Euclidean GCD)* `steinGcd a b = Nat.gcd a b`.
2. *(Divisibility)* `steinGcd a b ∣ a` and `steinGcd a b ∣ b`.
3. *(Universal GCD Property)* For every $d \in \mathbb{N}$, if $d \mid a$ and $d \mid b$, then $d \mid \mathrm{steinGcd}(a, b)$.

## Proof Overview

1. **Termination:** In every recursive branch where $a > 0$ and $b > 0$, the sum $a + b$ strictly decreases, giving well-founded termination via `termination_by a + b`.
2. **Parity and Scaling Identities:**
   - `odd_dvd_of_dvd_two_mul`: if $g$ is odd and $g \mid 2a$, then $g \mid a$.
   - `gcd_two_mul_two_mul`: $\gcd(2a, 2b) = 2 \gcd(a, b)$.
   - `gcd_two_mul_odd_right` and `gcd_odd_left_two_mul`: when one argument is odd, halving the even argument preserves $\gcd$.
   - `gcd_sub_right` and `gcd_sub_left`: subtracting the smaller argument from the larger preserves $\gcd$.
3. **Strong Induction on $a + b$ (`steinGcd_eq_gcd_aux`):** Inducting on $n$ with $a + b \le n$, each of the seven branches of `steinGcd` reduces directly to `Nat.gcd a b` using the corresponding identity above (combining subtraction with halving when both $a, b$ are odd so $b - a$ or $a - b$ is even).
4. **Universal Property (`steinGcd_dvd_left`, `steinGcd_dvd_right`, `dvd_steinGcd`):** Immediate corollaries of `steinGcd_eq_gcd` and the defining properties of `Nat.gcd`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.BinaryGcdStein`) |
|---|---|
| Stein's binary GCD algorithm | `steinGcd` |
| Odd divisor cancellation ($g$ odd, $g \mid 2a \implies g \mid a$) | `odd_dvd_of_dvd_two_mul` |
| Common factor of $2$ ($\gcd(2a, 2b) = 2\gcd(a,b)$) | `gcd_two_mul_two_mul` |
| Halving even argument with odd partner | `gcd_two_mul_odd_right`, `gcd_odd_left_two_mul` |
| Subtraction invariance of $\gcd$ | `gcd_sub_right`, `gcd_sub_left` |
| Strong induction invariant on $a + b$ | `steinGcd_eq_gcd_aux` |
| Main Theorem 1: equivalence with `Nat.gcd` | `steinGcd_eq_gcd` |
| Main Theorem 2a–2b: common divisor | `steinGcd_dvd_left`, `steinGcd_dvd_right` |
| Main Theorem 2c: universal greatest divisor | `dvd_steinGcd` |
