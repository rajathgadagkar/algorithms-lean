# Horner's Method & Synthetic Division (Ruffini's Rule)

## Historical Context

William George Horner (1819) and Paolo Ruffini (1804) popularized nested polynomial evaluation and synthetic division—techniques with roots stretching back to Qin Jiushao's *Mathematical Treatise in Nine Sections* (1247) and Sharaf al-Dīn al-Ṭūsī (c. 1200). Horner's scheme evaluates a degree-$n$ polynomial in $n$ multiplications and $n$ additions (optimal for general coefficients by Ostrowski–Pan), and its intermediate accumulators simultaneously yield the exact quotient and remainder upon division by a linear factor $(x - r)$ (Ruffini's Rule), immediately implying the Polynomial Remainder Theorem and the Polynomial Factor Theorem.

## Theorem Statement

Represent a polynomial $p(x) = a_0 + a_1 x + \dots + a_n x^n \in \mathbb{Z}[x]$ as a list `Poly := List Int` of coefficients in ascending power order `[a₀, a₁, ..., aₙ]`. Let `evalNaive p x` compute $\sum_{k=0}^n a_k x^k$ directly, let `evalHorner p x` compute $a_0 + x(a_1 + x(\dots))$, and let `synDiv p r` compute Ruffini's synthetic division `(synDivQuot p r, synDivRem p r)` by $(x - r)$.

**Theorem (Horner's Method, Polynomial Ring Homomorphism, Remainder & Factor Theorems).** For all polynomials $p, q \in \mathbb{Z}[x]$ and $r, x \in \mathbb{Z}$:
1. *(Horner Equivalence, `evalHorner_eq_evalNaive`)* `evalHorner p x = evalNaive p x`.
2. *(Evaluation Ring Homomorphism, `evalHorner_polyAdd`, `evalHorner_polyScale`, `evalHorner_polyMul`)* `evalHorner` preserves polynomial addition, scalar multiplication, and convolution multiplication (`polyMul`).
3. *(Remainder Evaluation, `synDivRem_eq_evalHorner`)* `synDivRem p r = evalHorner p r`.
4. *(Polynomial Remainder Theorem / Ruffini's Rule, `polynomial_remainder_theorem`)*
   $$\mathrm{evalHorner}\;p\;x = (x - r) \cdot \mathrm{evalHorner}\;(\mathrm{synDivQuot}\;p\;r)\;x + \mathrm{evalHorner}\;p\;r.$$
5. *(Polynomial Factor Theorem, `polynomial_factor_theorem`)*
   $$\mathrm{evalHorner}\;p\;r = 0 \iff \exists q \in \mathbb{Z}[x],\; \forall x \in \mathbb{Z},\; \mathrm{evalHorner}\;p\;x = (x - r) \cdot \mathrm{evalHorner}\;q\;x.$$

## Proof Overview

1. **Power-Shift Lemma & Horner Equivalence (`evalNaiveAux_shift`, `evalHorner_eq_evalNaive`):** Structural induction on $p$ shows $\mathrm{evalNaiveAux}\;p\;x\;(k+1) = x \cdot \mathrm{evalNaiveAux}\;p\;x\;k$, from which induction on $p$ immediately proves `evalHorner p x = evalNaive p x`.
2. **Ring Homomorphism (`evalHorner_polyAdd`, `evalHorner_polyScale`, `evalHorner_polyMul`):** Structural induction on $p$ verifies that Horner evaluation commutes with coefficient-wise addition, scaling, and Cauchy-product multiplication.
3. **Synthetic Division Specification (`synDivRem_eq_evalHorner`, `synDiv_spec`):** Structural induction on $p = a :: ps$ shows that the remainder accumulator of `synDiv` obeys the exact same recurrence as `evalHorner p r`, and algebraic rearrangement of $a + x((x - r) Q(x) + R) = (x - r)(R + x Q(x)) + (a + r R)$ establishes Ruffini's division identity `synDiv_spec`.
4. **Remainder & Factor Theorems (`polynomial_remainder_theorem`, `polynomial_factor_theorem`):** Substituting `synDivRem_eq_evalHorner` into `synDiv_spec` gives the Polynomial Remainder Theorem; setting $p(r) = 0$ exhibits $q = \mathrm{synDivQuot}\;p\;r$ for the forward direction of the Factor Theorem, while evaluating at $x = r$ gives the converse.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.HornerSyntheticDivision`) |
|---|---|
| Polynomial in ascending coefficient order | `Poly` (`List Int`) |
| Naive power-sum evaluation | `evalNaiveAux`, `evalNaive` |
| Horner's nested evaluation | `evalHorner` |
| Polynomial arithmetic ($+$, scalar $\cdot$, $\times$) | `polyAdd`, `polyScale`, `polyMul` |
| Ruffini's synthetic division, quotient, remainder | `synDiv`, `synDivQuot`, `synDivRem` |
| Main Theorem 1: Horner equivalence | `evalHorner_eq_evalNaive` |
| Evaluation homomorphism properties | `evalHorner_polyAdd`, `evalHorner_polyScale`, `evalHorner_polyMul` |
| Synthetic division remainder & identity | `synDivRem_eq_evalHorner`, `synDiv_spec` |
| Main Theorem 2a: Polynomial Remainder Theorem | `polynomial_remainder_theorem` |
| Main Theorem 2b: Polynomial Factor Theorem | `polynomial_factor_theorem` |
