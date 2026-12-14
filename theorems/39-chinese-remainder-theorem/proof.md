# Chinese Remainder Theorem & Constructive Reconstruction

## Historical Context

The earliest known statement of the Chinese Remainder Theorem appears in the 3rd-century CE Chinese mathematical treatise *Sunzi Suanjing* (*The Mathematical Classic of Sunzi*), which asks for a number leaving remainders $2, 3, 2$ when divided by $3, 5, 7$, respectively, and gives an explicit reconstruction recipe. Qin Jiushao (*Shushu Jiuzhang*, 1247) generalized the method to arbitrary pairwise-coprime (and even non-coprime) moduli using the *Dayan* (extended Euclidean) procedure, and Carl Friedrich Gauss placed the theorem in its modern algebraic framework in *Disquisitiones Arithmeticae* (1801). Today, constructive CRT reconstruction is indispensable in fast RSA decryption (CRT-RSA), modular arithmetic for big-integer polynomial multiplication, secret sharing, and error-correcting codes.

## Theorem Statement

Let `extGcd a b` compute integer Bézout coefficients $(u, v) \in \mathbb{Z}^2$, let `crt2 r₁ m₁ r₂ m₂` be the constructive two-modulus CRT solver, and for a list of congruences `cs : List (Nat × Nat)` let `prodMod cs` be $\prod_{(r, m) \in \mathrm{cs}} m$ and `crtList cs` be the constructive multi-modulus solver. Then:

1. **Bézout's Identity (`bezout_identity`, `bezout_coprime`):** For all $a, b \in \mathbb{N}$,
   $$a \cdot u + b \cdot v = \gcd(a, b) \quad \text{in } \mathbb{Z},$$
   where $(u, v) = \mathrm{extGcd}(a, b)$.
2. **Two-Modulus CRT (`crt2_lt`, `crt2_spec`, `crt2_unique`):** For positive coprime moduli $m_1, m_2$ ($\gcd(m_1, m_2) = 1$), $x = \mathrm{crt2}(r_1, m_1, r_2, m_2)$ satisfies:
   - $x < m_1 m_2$,
   - $x \bmod m_1 = r_1 \bmod m_1$ and $x \bmod m_2 = r_2 \bmod m_2$,
   - **Uniqueness:** if $y \bmod m_1 = z \bmod m_1$ and $y \bmod m_2 = z \bmod m_2$, then $y \bmod (m_1 m_2) = z \bmod (m_1 m_2)$.
3. **General Pairwise-Coprime CRT (`crtList_lt`, `crtList_spec`, `crtList_unique`):** If every $(r, m) \in \mathrm{cs}$ has $m > 0$ (`AllPos cs`) and the moduli are pairwise coprime (`PairwiseCoprime cs`), then:
   - $\mathrm{crtList}(\mathrm{cs}) < \mathrm{prodMod}(\mathrm{cs})$,
   - $\mathrm{crtList}(\mathrm{cs}) \bmod m = r \bmod m$ for every $(r, m) \in \mathrm{cs}$,
   - **Uniqueness:** if $x \bmod m = y \bmod m$ for every $(r, m) \in \mathrm{cs}$, then $x \bmod \mathrm{prodMod}(\mathrm{cs}) = y \bmod \mathrm{prodMod}(\mathrm{cs})$.

## Proof Overview

- **Bézout's Identity:** Well-founded induction on $b$ using `Nat.gcd a b = Nat.gcd b (a % b)` and $(a \bmod b) = a - b \lfloor a / b \rfloor$ in $\mathbb{Z}$.
- **Two-Modulus Existence:** Given $m_1 u + m_2 v = 1$, form $X = r_1 (m_2 v) + r_2 (m_1 u) \in \mathbb{Z}$ and set $x = (X \bmod (m_1 m_2)).\mathrm{toNat}$. Since $m_2 v = 1 - m_1 u$, $X - r_1 = m_1 u (r_2 - r_1)$ is divisible by $m_1$, and similarly $m_2 \mid (X - r_2)$. Because $m_1 m_2 \mid (X - x)$, both $m_1$ and $m_2$ divide $x - r_1$ and $x - r_2$ respectively.
- **Two-Modulus Uniqueness:** If $x - y = m_1 k_1 = m_2 k_2$ in $\mathbb{Z}$, multiplying by $1 = m_1 u + m_2 v$ gives $x - y = m_1 m_2 (k_2 u + k_1 v)$, hence $x \equiv y \pmod{m_1 m_2}$.
- **General Pairwise-Coprime CRT:** Structural induction on `cs`. Using the Bézout-derived coprime-product lemma ($\gcd(a, b) = 1 \land \gcd(a, c) = 1 \Rightarrow \gcd(a, bc) = 1$), each head modulus $m$ is coprime to the tail product $M = \mathrm{prodMod}(\mathrm{rest})$. Combining $(r, m)$ with $(\mathrm{crtList}(\mathrm{rest}), M)$ via `crt2` preserves all tail congruences because $m' \mid M$ for every $(r', m') \in \mathrm{rest}$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.ChineseRemainderTheorem`) |
|---|---|
| Extended Euclidean algorithm & Bézout's identity | `extGcd`, `bezout_identity`, `bezout_coprime` |
| Two-modulus constructive CRT solver & range bound | `crt2`, `crt2_lt` |
| Two-modulus existence & uniqueness mod $m_1 m_2$ | `crt2_spec`, `crt2_unique` |
| Congruence-list product, positivity, pairwise coprimality | `prodMod`, `AllPos`, `PairwiseCoprime` |
| General constructive CRT solver, existence & uniqueness | `crtList`, `crtList_lt`, `crtList_spec`, `crtList_unique` |
