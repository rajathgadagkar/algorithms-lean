# Fermat's Little Theorem & Miller–Rabin Strong Pseudoprime Soundness

## Historical Context

Pierre de Fermat stated in 1640 that $a^{p-1} \equiv 1 \pmod{p}$ for every prime $p$ and integer $a$ not divisible by $p$, laying the foundation for modular primality tests. Because Carmichael numbers (such as $561 = 3 \times 11 \times 17$) pass Fermat's congruence for every coprime base despite being composite, Gary Miller (1976) and Michael Rabin (1980) strengthened the test using the fact that the only square roots of $1$ modulo a prime $p$ are $\pm 1 \pmod{p}$. Writing $p - 1 = 2^s \cdot d$ (with $d$ odd), every prime $p$ must pass the Miller–Rabin strong probable-prime test for every base $a$ with $p \nmid a$, guaranteeing zero false negatives and ensuring that any failing base is a sound compositeness certificate.

## Theorem Statement

Define primality `IsPrime p := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` and the Miller–Rabin strong probable-prime condition for `n - 1 = 2^s * d`:
```lean
def MillerRabinPasses (n s d a : Nat) : Prop :=
  (a ^ d) % n = 1 ∨ ∃ r, r < s ∧ (a ^ (2 ^ r * d)) % n = n - 1
```

**Theorem (Fermat's Little Theorem & Miller–Rabin Soundness).**
1. **Euclid's Lemma (`euclid_lemma`):** `IsPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b`.
2. **Fermat's Little Theorem (`fermat_little_theorem`):** `IsPrime p → ¬(p ∣ a) → (a ^ (p - 1)) % p = 1`.
3. **Square Roots of Unity Mod Prime (`sqrt_one_mod_prime`):** `IsPrime p → (x * x) % p = 1 % p → x % p = 1 % p ∨ x % p = p - 1`.
4. **Miller–Rabin Soundness (`miller_rabin_sound`):** For every prime `p` with `p - 1 = 2^s * d` and every base `a` with `¬(p ∣ a)`, `MillerRabinPasses p s d a` holds (zero false negatives).
5. **Compositeness Certificate (`miller_rabin_composite_cert`):** If `p - 1 = 2^s * d`, `¬(p ∣ a)`, and `¬ MillerRabinPasses p s d a`, then `¬ IsPrime p`.

## Proof Overview

- **Bézout's Identity & Euclid's Lemma (`egcd_spec`, `euclid_lemma`):** Define the extended Euclidean algorithm `egcd a b : Int × Int` by strong recursion on `b` and prove `(egcd a b).1 * a + (egcd a b).2 * b = gcd a b`. If `IsPrime p`, `p ∣ a * b`, and `¬(p ∣ a)`, then `gcd p a = 1`; multiplying Bézout's identity by `b` expresses `b` as an integer multiple of `p`, yielding `p ∣ b`.
- **Freshman's Dream & Fermat's Little Theorem (`prime_dvd_choose`, `freshmans_dream`, `fermat_pow_mod`, `fermat_little_theorem`):** From `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k` and Euclid's Lemma, `p ∣ choose p k` for `0 < k < p`. Expanding `(a + 1)^p` via the binomial theorem drops all middle terms modulo `p`, giving `(a + 1)^p % p = (a^p + 1) % p`. Induction on `a` gives `a^p % p = a % p`, so `p ∣ a * (a^(p - 1) - 1)`; Euclid's Lemma cancels `a` when `¬(p ∣ a)`, yielding `a^(p - 1) % p = 1`.
- **Square Roots of Unity Mod Prime (`sqrt_one_mod_prime`):** Let `r = x % p < p`. Since `(r * r) % p = 1`, `r > 0` and `p ∣ r * r - 1 = (r - 1) * (r + 1)`. Euclid's Lemma gives `p ∣ r - 1` (forcing `r = 1`) or `p ∣ r + 1` (forcing `r = p - 1`).
- **Miller–Rabin Soundness (`miller_rabin_descent`, `miller_rabin_sound`):** By Fermat's Little Theorem, `a^(2^s * d) % p = 1`. Inducting on `s` and repeatedly applying `sqrt_one_mod_prime` to `a^(2^k * d)` either hits `p - 1` at some `r < s` or descends all the way to `a^d % p = 1`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Primality predicate | `IsPrime` |
| Extended Euclidean algorithm & Bézout's identity | `egcd`, `egcd_spec` |
| Euclid's Lemma | `Algorithms.MillerRabinFermat.euclid_lemma` |
| Binomial coefficients & expansion | `choose`, `prime_dvd_choose`, `binomial_expansion` |
| Freshman's Dream & Fermat's Little Theorem | `freshmans_dream`, `fermat_pow_mod`, `Algorithms.MillerRabinFermat.fermat_little_theorem` |
| Square roots of unity modulo prime | `Algorithms.MillerRabinFermat.sqrt_one_mod_prime` |
| Miller–Rabin test predicate | `MillerRabinPasses` |
| Miller–Rabin soundness & compositeness certificate | `Algorithms.MillerRabinFermat.miller_rabin_sound`, `miller_rabin_composite_cert` |
