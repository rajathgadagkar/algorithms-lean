# Euclidean & Extended Euclidean Algorithm: GCD, Bézout's Identity & Lamé's Bound

## Historical Context

The Euclidean algorithm—recorded in Book VII, Propositions 1–2 of Euclid's *Elements* (~300 BCE)—is the oldest nontrivial algorithm still in active use today. It computes the greatest common divisor $\gcd(a, b)$ via repeated remainder reduction $(a, b) \mapsto (b, a \bmod b)$. Its extended variant, closely associated with Étienne Bézout (1779) and Claude Gaspard Bachet de Méziriac (1624), simultaneously computes integer coefficients $x, y \in \mathbb{Z}$ satisfying **Bézout's Identity** $ax + by = \gcd(a, b)$, enabling modular inversion, RSA key generation, and the Chinese Remainder Theorem.

In 1844, Gabriel Lamé proved that the worst-case inputs for the Euclidean algorithm are consecutive Fibonacci numbers, establishing the first rigorous worst-case time-complexity analysis of an algorithm in history: the number of division steps is bounded by $O(\log b)$.

## Theorem Statement

Let `euclidGcd a b`, `extGcd a b`, and `euclidSteps a b` denote the Euclidean GCD, Extended Euclidean algorithm, and remainder-step counter on $a, b \in \mathbb{N}$, and let `fib` be the Fibonacci sequence ($\mathrm{fib}(0) = 0$, $\mathrm{fib}(1) = 1$, $\mathrm{fib}(n+2) = \mathrm{fib}(n+1) + \mathrm{fib}(n)$). Then:

1. **Universal Property of GCD (`euclidGcd_dvd`, `dvd_euclidGcd_iff`):**
   $$\mathrm{euclidGcd}(a, b) \mid a \;\land\; \mathrm{euclidGcd}(a, b) \mid b,$$
   and for every $d \in \mathbb{N}$,
   $$d \mid \mathrm{euclidGcd}(a, b) \iff (d \mid a \land d \mid b).$$
2. **Bézout's Identity (`bezout_identity`, `extGcd_spec`):** For $(g, x, y) = \mathrm{extGcd}(a, b)$,
   $$g = \mathrm{euclidGcd}(a, b) \quad \text{and} \quad (a : \mathbb{Z}) \cdot x + (b : \mathbb{Z}) \cdot y = (g : \mathbb{Z}).$$
3. **Lamé's Theorem (`lame_strict`, `lame_bound`, `euclidSteps_log_bound`):**
   - For $a > b > 0$: $a \ge \mathrm{fib}(\mathrm{euclidSteps}(a, b) + 2)$ and $b \ge \mathrm{fib}(\mathrm{euclidSteps}(a, b) + 1)$.
   - For $a \ge b > 0$:
     $$b \ge \mathrm{fib}(\mathrm{euclidSteps}(a, b) + 1) \quad \text{and} \quad 2^{\lfloor \mathrm{euclidSteps}(a, b) / 2 \rfloor} \le b.$$

## Proof Overview

All three theorems proceed by well-founded induction on $b$ using $a \bmod b < b$ for $b > 0$:
- **GCD Universal Property:** From the division identity $b \cdot (a / b) + (a \bmod b) = a$, the common divisors of $(a, b)$ are identical to the common divisors of $(b, a \bmod b)$.
- **Bézout's Identity:** If $(g, x', y') = \mathrm{extGcd}(b, a \bmod b)$ satisfies $b x' + (a \bmod b) y' = g$, substituting $(a \bmod b) = a - b \cdot (a / b)$ in $\mathbb{Z}$ yields
  $$a y' + b \bigl(x' - (a / b) y'\bigr) = b x' + \bigl(a - b (a / b)\bigr) y' = g.$$
- **Lamé's Bound:** For $a > b > 0$, if $a \bmod b = 0$ then $\mathrm{euclidSteps}(a, b) = 1$, $b \ge 1 = F_2$, and $a \ge 2 = F_3$. Otherwise $b > a \bmod b > 0$; the inductive hypothesis gives $b \ge F_{k+2}$ and $a \bmod b \ge F_{k+1}$ where $k = \mathrm{euclidSteps}(b, a \bmod b)$. Since $a > b$, $a / b \ge 1$, so $a = b(a / b) + (a \bmod b) \ge b + (a \bmod b) \ge F_{k+2} + F_{k+1} = F_{k+3}$. Combining this with the exponential Fibonacci lower bound $2^n \le F_{2n+1}$ (`fib_exp_lower_bound`) yields $2^{\lfloor \mathrm{euclidSteps}(a, b) / 2 \rfloor} \le b$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.EuclidGcdExtended`) |
|---|---|
| Euclidean GCD, Extended GCD, step counter, Fibonacci | `euclidGcd`, `extGcd`, `euclidSteps`, `fib` |
| Divisibility & universal property of GCD | `euclidGcd_dvd`, `dvd_euclidGcd`, `dvd_euclidGcd_iff` |
| Bézout's Identity & Extended GCD spec | `extGcd_fst`, `bezout_identity`, `extGcd_spec` |
| Lamé's Theorem (strict & general) | `lame_strict`, `lame_bound` |
| Exponential Fibonacci bound & $O(\log b)$ steps | `fib_exp_lower_bound`, `fib_mono`, `euclidSteps_log_bound` |
