# Floyd's Tortoise and Hare Cycle Detection Algorithm

## Historical Context

Floyd's tortoise-and-hare algorithm—attributed to Robert W. Floyd in 1967 and popularized by Donald E. Knuth (*The Art of Computer Programming*, Vol. 2, Section 3.1, Exercise 6)—detects cycles in the orbit $x_t = f^t(x_0)$ of any deterministic state transition function $f$ using only $O(1)$ auxiliary memory and $O(\mu + \lambda)$ evaluations of $f$, where $\mu$ is the preperiod (tail length) and $\lambda$ is the cycle length. Beyond linked-list cycle detection, it underpins Pollard's $\rho$ integer factorization and discrete-logarithm algorithms.

## Theorem Statement

For any function `f : α → α`, starting point `x : α`, and step count `k : Nat`, let `iter f k x` denote $f^k(x)$.
- An orbit is *eventually periodic* (`EventuallyPeriodic f x μ lam`) if `0 < lam` and `∀ t ≥ μ, iter f (t + lam) x = iter f t x`.
- `lam` is the *minimal period* starting at `μ` (`MinimalPeriod f x μ lam`) if `EventuallyPeriodic f x μ lam` and `∀ d, 0 < d → d < lam → iter f (μ + d) x ≠ iter f μ x`.

**Theorem (Floyd's Cycle Detection & Cycle-Entry Recovery).**
1. **Finite-Domain Eventual Periodicity (`pigeonhole_fin`, `fin_eventually_periodic`):** Every function `f : Fin n → Fin n` from any starting point `x : Fin n` has an eventually periodic orbit (`∃ μ lam, EventuallyPeriodic f x μ lam`).
2. **Meeting Guarantee (`floyd_meeting`):** If `EventuallyPeriodic f x μ lam`, then there exists `k` with `1 ≤ k ≤ μ + lam`, `μ ≤ k`, and `lam ∣ k` such that `iter f k x = iter f (2 * k) x`.
3. **Cycle-Entry Recovery (`floyd_cycle_entry_recovery`):** Whenever `EventuallyPeriodic f x μ lam` and `iter f k x = iter f (2 * k) x`, advancing both `x` and the meeting point `iter f k x` by `μ` steps reaches the exact cycle entry: `iter f μ (iter f k x) = iter f μ x`.
4. **Period Divisibility (`floyd_meeting_dvd_period`):** When `MinimalPeriod f x μ lam`, every meeting step `k` (`iter f k x = iter f (2 * k) x`) satisfies `lam ∣ k`.

## Proof Overview

- **Pigeonhole Principle (`pigeonhole_fin`) & Finite Orbits (`fin_eventually_periodic`):** By induction on `n`, any `g : Fin (n + 1) → Fin n` has `i < j` with `g i = g j` (either some `i < n + 1` collides with `g (n + 1)`, or deleting the image value `g (n + 1)` yields a compressed map `Fin (n + 1) → Fin n` to which the IH applies). Applying this to `i ↦ iter f i x` gives `iter f i x = iter f j x`, hence `EventuallyPeriodic f x i (j - i)`.
- **Meeting Guarantee (`floyd_meeting`):** Choose `m = μ / lam + 1` and `k = m * lam`. Since `lam > 0`, `1 ≤ k`, `μ ≤ k ≤ μ + lam`, and `lam ∣ k`. Because `k ≥ μ`, `iter_add_mul_period` yields `iter f (2 * k) x = iter f (k + m * lam) x = iter f k x`.
- **Cycle-Entry Recovery (`floyd_cycle_entry_recovery`):** From `iter f k x = iter f (2 * k) x`, shifting shows `iter f (t + k) x = iter f t x` for all `t ≥ k` (`iter_periodic_from_meeting`). Letting `q = k * lam ≥ k`, three applications of periodicity give:
  $$f^{\mu + k}(x) = f^{\mu + k + q}(x) = f^{(\mu + q) + k}(x) = f^{\mu + q}(x) = f^{\mu}(x).$$
- **Period Divisibility (`floyd_meeting_dvd_period`):** Combining `iter f (μ + k) x = iter f μ x` with division `k = (k / lam) * lam + k % lam` yields `iter f (μ + k % lam) x = iter f μ x`. By minimality of `lam`, `k % lam = 0`, so `lam ∣ k`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| $k$-fold function iteration $f^k(x)$ | `iter`, `iter_add` |
| Eventually periodic orbit & minimal period | `EventuallyPeriodic`, `MinimalPeriod` |
| Pigeonhole principle on `Fin` | `Algorithms.FloydCycleDetection.pigeonhole_fin` |
| Eventual periodicity of finite endofunctions | `Algorithms.FloydCycleDetection.fin_eventually_periodic` |
| Tortoise-and-hare meeting guarantee | `Algorithms.FloydCycleDetection.floyd_meeting` |
| Cycle-entry recovery theorem | `Algorithms.FloydCycleDetection.floyd_cycle_entry_recovery` |
| Minimal period divisibility at meeting | `Algorithms.FloydCycleDetection.floyd_meeting_dvd_period` |
