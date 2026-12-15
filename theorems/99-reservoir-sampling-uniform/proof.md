# Reservoir Sampling — Exact Uniform $k/n$ Inclusion Invariant

## Historical Context

**Reservoir Sampling** (Algorithm R), attributed to Alan Waterman and popularized by Donald E. Knuth (*The Art of Computer Programming*, Vol. 2) and Jeffrey Scott Vitter (1985), maintains a uniform random sample of size $k$ from a stream of unknown length $n \ge k$ in a single pass using $O(k)$ memory. The first $k$ items fill the reservoir deterministically; thereafter, the $t$-th item ($t > k$) is accepted with probability $k/t$, replacing one of the $k$ currently held items chosen uniformly at random. Despite the asymmetry of the streaming process, every item seen so far has exact inclusion probability $k/n$.

## Theorem Statement

We model exact non-negative rationals `NNRat` as pairs `(num, den)` with `0 < den` under cross-multiplied equivalence `NNRat.eq a b : a.num * b.den = b.num * a.den`. For reservoir size $k \ge 1$ and stream step $t \ge k$:
- `selectProb k t ht` is $k / t$;
- `slotProb k hk` is $1 / k$;
- `evictProb k hk t ht` is $(k / t) \cdot (1 / k)$;
- `surviveProb k hk t ht` is $1 - (k / t) \cdot (1 / k)$.

The exact inclusion probability `inclusionProb k hk n i` of 0-indexed item $i$ after $n$ items is defined recursively:
- for $n \le k$, it is $1$ if $i < n$ and $0$ otherwise;
- for $n + 1 > k$, previously arrived items ($i < n$) survive with probability `inclusionProb k hk n i * surviveProb k hk (n + 1)`, the newly arrived item ($i = n$) is selected with probability `selectProb k (n + 1)`, and future items ($i > n$) have probability $0$.

**Theorem (Reservoir Sampling Exact Uniformity).**
1. *(Survival Probability Identity, `surviveProb_eq`)* For all $1 \le k \le t$,
   $$1 - \frac{k}{t} \cdot \frac{1}{k} = \frac{t - 1}{t}.$$
2. *(General $k$-Reservoir Uniformity, `reservoir_k_uniform`)* For every $k \ge 1$, every stream length $n \ge k$, and every $i < n$,
   $$\mathrm{inclusionProb}(k, n, i) = \frac{k}{n}.$$
3. *(Uniform 1-Reservoir Theorem, `reservoir_1_uniform`)* For $k = 1$, $n \ge 1$, and every $i < n$,
   $$\mathrm{inclusionProb}(1, n, i) = \frac{1}{n}.$$
4. *(Symmetry, `reservoir_uniform_symmetry`)* For every $1 \le k \le n$ and any $i, j < n$,
   $$\mathrm{inclusionProb}(k, n, i) = \mathrm{inclusionProb}(k, n, j).$$

## Proof Overview

1. **Exact Non-Negative Rational Arithmetic (`NNRat`):** We establish reflexivity, symmetry, transitivity (`eq_refl`, `eq_symm`, `eq_trans`), congruence of addition and multiplication (`eq_add_congr`, `eq_mul_congr`), and the complement identity (`add_complement_eq_one`) directly over `Nat` via cross-multiplication.
2. **Survival Probability Identity (`surviveProb_eq`):** Expanding `1 - (k / t) * (1 / k)` yields numerator $tk - k = (t - 1)k$ and denominator $tk$, whose cross-product with $(t - 1)/t$ satisfies $((t - 1)k) t = (t - 1)(tk)$.
3. **Induction on Stream Length (`reservoir_k_uniform`):**
   - *Base case ($m + 1 = k$):* Every item $i < k$ is deterministically included with probability $1/1 = k/k$.
   - *Inductive step ($m + 1 > k$, so $k \le m$):*
     - For a newly arrived item $i = m$, `inclusionProb` equals `selectProb k (m + 1)` $= k / (m + 1)$ by definition.
     - For a previously arrived item $i < m$, the inductive hypothesis gives `inclusionProb k hk m i = k / m`, and `surviveProb_eq` gives `surviveProb k hk (m + 1) = m / (m + 1)`. By `eq_mul_congr` and exact cross-multiplied cancellation $(k \cdot m)(m + 1) = k (m (m + 1))$, the product equals $k / (m + 1)$.
4. **Specializations (`reservoir_1_uniform`, `reservoir_uniform_symmetry`):** Setting $k = 1$ yields the 1-reservoir theorem; combining `reservoir_k_uniform` at $i$ and $j$ via `eq_trans` and `eq_symm` yields exact symmetry.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.ReservoirSampling`) |
|---|---|
| Non-negative rationals & equivalence | `NNRat`, `NNRat.eq`, `NNRat.zero`, `NNRat.one`, `NNRat.ofFrac` |
| Rational operations & congruence | `NNRat.add`, `NNRat.mul`, `NNRat.complement`, `NNRat.eq_trans`, `NNRat.eq_mul_congr` |
| Selection, slot, eviction, survival probabilities | `selectProb`, `slotProb`, `evictProb`, `evictProb_le_one`, `surviveProb` |
| Recursive inclusion probability | `inclusionProb` |
| (1) Survival Probability Identity | `surviveProb_eq` |
| (2) General $k$-Reservoir Uniformity | `reservoir_k_uniform` |
| (3) Uniform 1-Reservoir Theorem | `reservoir_1_uniform` |
| (4) Exact Item Symmetry | `reservoir_uniform_symmetry` |
