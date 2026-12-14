# Theorem 40: Sieve of Eratosthenes & Trial-Division Primality Correctness

## Historical Context

The **Sieve of Eratosthenes**, attributed to **Eratosthenes of Cyrene** (c. 240 BCE) and preserved by Nicomachus of Gerasa, is one of the oldest and most celebrated algorithms in mathematics and computer science. To list all prime numbers up to $n$, it iteratively selects the smallest remaining unmarked integer $p \ge 2$ (which must be prime) and crosses out all proper multiples of $p$ up to $n$. By Mertens' theorem, the sieve performs $O(n \log \log n)$ operations—dramatically faster than naive trial division.

The theoretical foundation of both the sieve and trial division is the **square-root divisor lemma**: every composite integer $n \ge 2$ possesses a prime divisor $p$ with $p^2 \le n$.

---

## Theorem Statement

Define `IsPrime n := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n`.

1. **Prime Factor Existence (`exists_prime_dvd`):** Every integer $n \ge 2$ has a prime divisor $p \mid n$.
2. **Square-Root Divisor Lemma (`sqrt_divisor_lemma`):** If $n \ge 2$ is not prime, then there exists a prime $p$ such that $p \mid n$ and $p^2 \le n$.
3. **Trial-Division Primality (`isPrimeTrial_iff`):** Trial division up to $\sqrt{n}$ decides `IsPrime n` exactly: `isPrimeTrial n = true ↔ IsPrime n`.
4. **Sieve Soundness & Completeness (`sieve_mem_iff`, `sieve_mem_iff_all`):** For every $n \in \mathbb{N}$ and every $k \le n$,
   $$k \in \mathrm{sieve}(n) \iff \mathrm{IsPrime}(k),$$
   and globally $k \in \mathrm{sieve}(n) \iff k \le n \land \mathrm{IsPrime}(k)$.
5. **Ordering & Uniqueness (`sieve_sorted`, `sieve_nodup`):** `sieve n` is strictly increasing (`List.Pairwise (· < ·)`) and duplicate-free (`List.Nodup`).

---

## Proof Overview

- **Square-Root Divisor Lemma:** By strong induction on $n$, any composite $n \ge 2$ factors as $n = a \cdot b$ with $1 < a, b < n$. Taking $\min(a, b)$ gives a factor $m \ge 2$ with $m^2 \le n$, and any prime divisor $p \mid m$ satisfies $p \mid n$ and $p^2 \le m^2 \le n$.
- **Sieve Loop Invariant:** Maintaining a strictly increasing candidate list `xs` of integers in $[2, n]$ whose elements are precisely those integers in $[p_{\min}, n]$ not divisible by any prime already emitted, the head `p` of `xs` cannot have any proper prime divisor (since any prime divisor $q < p$ would already have removed `p`). Hence `p` is prime, and filtering out multiples of `p` preserves the invariant for the tail while strictly decreasing list length.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Existence of a Prime Divisor | `Algorithms.SieveOfEratosthenes.exists_prime_dvd` |
| Square-Root Divisor Lemma | `Algorithms.SieveOfEratosthenes.sqrt_divisor_lemma` |
| Trial-Division Primality Correctness | `Algorithms.SieveOfEratosthenes.isPrimeTrial_iff` |
| Sieve Soundness & Completeness ($k \le n$) | `Algorithms.SieveOfEratosthenes.sieve_mem_iff` |
| Sieve Exact Characterization (All $k$) | `Algorithms.SieveOfEratosthenes.sieve_mem_iff_all` |
| Sieve Strictly Sorted | `Algorithms.SieveOfEratosthenes.sieve_sorted` |
| Sieve Duplicate-Free | `Algorithms.SieveOfEratosthenes.sieve_nodup` |
