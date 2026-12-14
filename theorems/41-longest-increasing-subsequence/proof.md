# Longest Increasing Subsequence (LIS), Patience Sorting & Erdős–Szekeres Theorem

## Historical Context

In 1935, Paul Erdős and George Szekeres proved their celebrated Ramsey-theoretic theorem that every sequence of more than $rs$ numbers contains either a strictly increasing subsequence of length $> r$ or a non-increasing subsequence of length $> s$. In 1961, Craige Schensted connected longest increasing subsequences to Young tableaux via the Robinson–Schensted correspondence, and C. L. Mallows (1962) introduced *patience sorting*, which greedily deals elements onto the leftmost pile whose top card is at least the new element. As emphasized by Aldous and Diaconis (1999), patience sorting simultaneously computes the exact LIS length (via back-pointer chains), constructs a minimum-size decomposition into non-increasing subsequences (a Dilworth-type min-max duality), and yields a direct constructive proof of the Erdős–Szekeres theorem.

## Theorem Statement

Let $xs : \mathrm{List}\ \mathbb{Z}$. Define:
- `IsIncSubseq sub xs`: `sub` is a subsequence of `xs` that is strictly increasing (`x₁ < x₂ < ...`).
- `IsNonIncSubseq sub xs`: `sub` is a subsequence of `xs` that is non-increasing (`x₁ ≥ x₂ ≥ ...`).
- `IsNonIncDecomp piles xs`: `xs` is partitioned in arrival order into non-increasing piles `piles` (each pile stored top-first, so `p.reverse` is a non-increasing subsequence of `xs`).
- `patiencePiles xs`: the piles built by greedily placing each element onto the leftmost pile whose top card `t` satisfies `x ≤ t`, or opening a new pile `[x]` at the right end.
- `patienceLIS xs`: the strictly increasing subsequence extracted by following back-pointer chains leftward from the top of the rightmost pile.

**Theorem (Weak Duality, Patience-Sorting Exactness, and Erdős–Szekeres).** For every list $xs : \mathrm{List}\ \mathbb{Z}$:
1. **Weak Duality (`weak_duality`):** For every non-increasing pile decomposition `piles` of `xs` and every strictly increasing subsequence `sub` of `xs`,
   $$|\mathrm{sub}| \le |\mathrm{piles}|.$$
2. **Patience-Sorting Exactness & Dilworth-Type Duality (`patienceLIS_exact`, `patienceLIS_optimal`):**
   - `patiencePiles xs` is a valid non-increasing pile decomposition of `xs`;
   - `patienceLIS xs` is a strictly increasing subsequence of `xs` with $|\mathrm{patienceLIS}(xs)| = |\mathrm{patiencePiles}(xs)|$;
   - for every strictly increasing subsequence `sub` of `xs`, $|\mathrm{sub}| \le |\mathrm{patienceLIS}(xs)|$;
   - for every non-increasing pile decomposition `piles` of `xs`, $|\mathrm{patienceLIS}(xs)| \le |\mathrm{piles}|$.
3. **Erdős–Szekeres Theorem (`erdos_szekeres`):** For all $r, s \in \mathbb{N}$, if $|xs| > r \cdot s$, then either there exists a strictly increasing subsequence of `xs` of length $> r$, or there exists a non-increasing subsequence of `xs` of length $> s$.

## Proof Overview

- **Weak Duality (`weak_duality_witness`, `weak_duality`):** By induction on `IsNonIncDecomp piles xs`, every strictly increasing subsequence `sub` of `xs` admits a duplicate-free assignment of its elements to pile indices `< |piles|` such that each assigned pile's current top card is $\le$ the assigned element of `sub`. When a new element $x$ is placed on pile `idx` (with $x \le \mathrm{top}$), no element $y$ of a strictly increasing prefix `sub'` ending before $x$ can have been assigned to `idx`, since that would imply $\mathrm{top} \le y < x$, contradicting $x \le \mathrm{top}$. By the pigeonhole principle for duplicate-free lists (`nodup_length_le`), $|\mathrm{sub}| \le |\mathrm{piles}|$.
- **Patience-Sorting Exactness (`chainInv_place_step`, `patienceLIS_exact`, `patienceLIS_optimal`):** Maintaining `(cards, chain)` pairs in `patienceChains`, we prove the loop invariant `ChainInv`: every pile $j$ is non-empty with top card $t$, and its back-pointer chain `ch` is a strictly increasing subsequence of length $j + 1$ whose elements are all $\le t$. When $x$ skips pile $j - 1$, we have $t_{j-1} < x$, so appending $x$ to pile $j - 1$'s chain produces a valid strictly increasing subsequence of length $j + 1$ ending at $x$. Taking the rightmost pile's chain yields `patienceLIS xs` of length $|\mathrm{patiencePiles}(xs)|$, which matches the weak duality upper bound.
- **Erdős–Szekeres (`erdos_szekeres`):** Let `piles = patiencePiles xs`. Its pile lengths sum to $|xs| > r \cdot s$ (`isNonIncDecomp_totalLength`). If $|\mathrm{piles}| > r$, then `patienceLIS xs` has length $> r$. Otherwise $|\mathrm{piles}| \le r$, so `totalLength piles > |piles| * s`, and list pigeonhole (`exists_pile_gt_of_totalLength_gt`) yields a pile $p \in \mathrm{piles}$ with $|p| > s$, whose reversal `p.reverse` is a non-increasing subsequence of `xs` of length $> s$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Subsequences & monotonicity | `Subseq`, `StrictlyInc`, `NonInc`, `IsIncSubseq`, `IsNonIncSubseq` |
| Non-increasing pile decomposition | `Algorithms.LongestIncreasingSubsequence.IsNonIncDecomp` |
| Pigeonhole principle (`Nodup`) | `Nodup`, `nodup_length_le` |
| Weak duality | `weak_duality_witness`, `weak_duality` |
| Patience sorting piles | `patiencePlace`, `patiencePiles` |
| Back-pointer LIS extraction | `patiencePlaceChain`, `patienceChains`, `patienceLIS` |
| Patience-sorting exactness & optimality | `patiencePiles_isNonIncDecomp`, `patienceLIS_exact`, `patienceLIS_optimal` |
| Erdős–Szekeres theorem | `Algorithms.LongestIncreasingSubsequence.erdos_szekeres` |
