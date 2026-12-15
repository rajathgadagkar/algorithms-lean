# Euler's Totient Theorem, Modular Inverse & RSA Round-Trip

## Historical Context

Leonhard Euler proved in 1763 that $a^{\varphi(m)} \equiv 1 \pmod m$ whenever $\gcd(a, m) = 1$, generalizing Fermat's Little Theorem (1640) to arbitrary composite moduli. Combined with the Extended Euclidean Algorithm for computing modular inverses and the Chinese Remainder Theorem, Euler's theorem underpins the correctness of the RSA public-key cryptosystem introduced by Ron Rivest, Adi Shamir, and Leonard Adleman in 1977.

## Theorem Statement

Let `IsPrime p` denote $2 \le p \land \forall d,\, d \mid p \implies d = 1 \lor d = p$, let `coprimes m` be the duplicate-free list of integers $1 \le k < m$ with $\gcd(k, m) = 1$, and let `totient m = (coprimes m).length` be Euler's totient $\varphi(m)$. Let `egcd a b` be the extended Euclidean algorithm returning Bézout coefficients $(u, v) \in \mathbb{Z}^2$ with $u a + v b = \gcd(a, b)$, and let `modInv a m` normalize $u \bmod m$ into $[0, m)$.

**Theorem (Euler's Totient Theorem, Modular Inverse, and RSA Round-Trip).**
1. *(Euler's Totient Theorem, `euler_totient_theorem`)* For $m > 1$ and $\gcd(a, m) = 1$,
   $$a^{\varphi(m)} \bmod m = 1.$$
2. *(Modular Inverse Existence, Spec, and Uniqueness, `modInv_spec`, `modInv_exists_iff`, `modInv_unique`)* For $m > 1$, there exists $x < m$ with $(a x) \bmod m = 1$ if and only if $\gcd(a, m) = 1$; when it exists, `modInv a m` is the unique such inverse in $[0, m)$.
3. *(RSA Round-Trip Core, `rsa_roundtrip`)* For distinct primes $p \neq q$ and exponents $e, d$ satisfying $(e d) \bmod ((p - 1)(q - 1)) = 1$,
   $$(x^e)^d \bmod (p q) = x \bmod (p q)$$
   for **every** $x \in \mathbb{N}$ (including messages divisible by $p$ or $q$).

## Proof Overview

1. **Extended Euclidean Algorithm & Coprime Cancellation (`egcd_spec`, `coprime_dvd_of_dvd_mul`, `coprime_mod_cancel`):** Well-founded recursion on $b$ establishes $u a + v b = \gcd(a, b)$. From Bézout's identity we deduce Euclid's lemma for coprime factors ($\gcd(a, m) = 1 \land m \mid a b \implies m \mid b$), closure of coprimality under multiplication (`coprime_mul_left`), and modular cancellation of coprime factors.
2. **Modular Inverse (`modInv_spec`, `modInv_exists_iff`, `modInv_unique`):** Reducing $u = (\mathrm{egcd}\;a\;m)_1$ modulo $m$ into $[0, m)$ yields an explicit inverse whenever $\gcd(a, m) = 1$; conversely, $(ax) \bmod m = 1$ forces $\gcd(a, m) \mid 1$. Uniqueness follows from `coprime_mod_cancel`.
3. **Bijection on Reduced Residues & Euler's Theorem (`mulMap_bijection_spec`, `euler_totient_theorem`):** Multiplication by $a$ modulo $m$ maps `coprimes m` injectively into itself (by `coprime_mod_cancel`) while preserving length, so the product of its elements equals the product of `coprimes m` (`listProd_eq_of_nodup_subset`). Factoring out $a^{\varphi(m)}$ (`listProd_map_mul_mod`) and canceling the coprime product $\prod_{k \in \mathrm{coprimes}\;m} k$ gives $a^{\varphi(m)} \equiv 1 \pmod m$.
4. **RSA Round-Trip for All Messages (`rsa_mod_prime`, `crt_mod_eq`, `rsa_roundtrip`):** For each prime $p$, we have $\varphi(p) = p - 1$ (`totient_prime`). Writing $ed = (p-1)(q-1)k + 1$, if $p \mid x$ then both $(x^e)^d$ and $x$ are $0 \bmod p$; if $p \nmid x$ then Euler's theorem gives $x^{p-1} \equiv 1 \pmod p$, so $x^{ed} \equiv x \pmod p$. Combining the congruences modulo distinct primes $p$ and $q$ via the Chinese Remainder Theorem (`crt_mod_eq`) yields $(x^e)^d \equiv x \pmod{pq}$ for all $x \in \mathbb{N}$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.EulerTotientRsa`) |
|---|---|
| Primality predicate | `IsPrime` |
| Extended Euclidean algorithm & Bézout identity | `egcd`, `egcd_spec` |
| Modular inverse & specification | `modInv`, `modInv_spec`, `modInv_exists_iff`, `modInv_unique` |
| Coprime divisibility & cancellation | `coprime_dvd_of_dvd_mul`, `coprime_mul_left`, `coprime_mod_cancel` |
| Reduced residue system & Euler's totient $\varphi(m)$ | `coprimes`, `totient`, `listProd`, `mulMap` |
| Multiplication-by-$a$ bijection on reduced residues | `mulMap_bijection_spec` |
| Main Theorem 1: Euler's Totient Theorem | `euler_totient_theorem` |
| Prime totient & CRT glue | `totient_prime`, `rsa_mod_prime`, `crt_mod_eq` |
| Main Theorem 3: RSA Round-Trip for all $x$ | `rsa_roundtrip` |
