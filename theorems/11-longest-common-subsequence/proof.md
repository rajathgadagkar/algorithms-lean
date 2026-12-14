# Longest Common Subsequence (LCS): Optimal Substructure & DP Correctness

## Historical Context

The Longest Common Subsequence (LCS) problem asks for the longest sequence that appears as a (not necessarily contiguous) subsequence of two given input sequences. It arose in the early 1970s in the context of file comparison (`diff`), computational biology (sequence alignment), and string-to-string correction.

Robert A. Wagner and Michael J. Fischer (1974) established the classic quadratic-time dynamic programming algorithm for string-to-string correction and LCS, while Daniel S. Hirschberg (1975) demonstrated how to reconstruct an optimal common subsequence in linear space $O(\min(m, n))$ while preserving $O(mn)$ time. The LCS recurrence remains one of the canonical examples of optimal substructure and overlapping subproblems in algorithm design.

## Theorem Statement

Let $\alpha$ be a type with decidable equality, and let $xs, ys \in \alpha^*$ be finite lists. Define $s \sqsubseteq xs$ (`IsSubseq s xs`) inductively by deleting zero or more elements from $xs$, and call $s$ a *common subsequence* of $xs$ and $ys$ if $s \sqsubseteq xs$ and $s \sqsubseteq ys$.

Let $\mathrm{lcsLen}(xs, ys)$ be the Wagner–Fischer dynamic programming recurrence:
$$\mathrm{lcsLen}([], ys) = 0, \qquad \mathrm{lcsLen}(xs, []) = 0,$$
$$\mathrm{lcsLen}(x :: xs, y :: ys) = \begin{cases} 1 + \mathrm{lcsLen}(xs, ys) & \text{if } x = y, \\ \max\bigl(\mathrm{lcsLen}(xs, y :: ys),\, \mathrm{lcsLen}(x :: xs, ys)\bigr) & \text{if } x \neq y, \end{cases}$$
and let $\mathrm{lcsSeq}(xs, ys)$ be the corresponding constructive witness extractor.

**Theorem (LCS DP Correctness).** For all $xs, ys \in \alpha^*$:
1. **Optimal Substructure:** $\mathrm{lcsLen}$ satisfies the matching-head and mismatching-head recurrences above.
2. **Soundness (Attainability):** $\mathrm{lcsSeq}(xs, ys) \sqsubseteq xs$, $\mathrm{lcsSeq}(xs, ys) \sqsubseteq ys$, and $|\mathrm{lcsSeq}(xs, ys)| = \mathrm{lcsLen}(xs, ys)$.
3. **Optimality (Upper Bound):** For every common subsequence $s$ of $xs$ and $ys$, $|s| \le \mathrm{lcsLen}(xs, ys)$.

## Proof Overview

All main properties are proved by well-founded induction on the combined input length $|xs| + |ys|$:

1. **Witness Soundness (`lcsSeq_sound`):**
   - If either list is empty, $\mathrm{lcsSeq}$ returns `[]`, which is a subsequence of every list (`IsSubseq.nil_left`) and has length $0 = \mathrm{lcsLen}$.
   - If $x = y$, prepending $x$ to $\mathrm{lcsSeq}(xs, ys)$ preserves both subsequence relations via `IsSubseq.take` and adds $1$ to the length.
   - If $x \neq y$, selecting the longer of $\mathrm{lcsSeq}(xs, y :: ys)$ and $\mathrm{lcsSeq}(x :: xs, ys)$ preserves both subsequence relations via `IsSubseq.skip` on the dropped head and attains $\max(\mathrm{lcsLen}(xs, y :: ys), \mathrm{lcsLen}(x :: xs, ys))$.

2. **Optimality (`lcsLen_optimal`):**
   - When either list is empty, the only subsequence is `[]` (`IsSubseq.eq_nil_of_nil_right`), whose length is $0$.
   - When $x = y$, invert $s \sqsubseteq x :: xs$ and $s \sqsubseteq y :: ys$. If both match the head (`take`/`take`), the tail $s'$ is a common subsequence of $(xs, ys)$, so $|s| = |s'| + 1 \le 1 + \mathrm{lcsLen}(xs, ys)$. If one skips and one takes, dropping the head of $s$ (`IsSubseq.of_cons_left`) still yields a common subsequence $s'$ of $(xs, ys)$ with $|s| = |s'| + 1 \le 1 + \mathrm{lcsLen}(xs, ys)$. If both skip, $|s| \le \mathrm{lcsLen}(xs, ys) \le 1 + \mathrm{lcsLen}(xs, ys)$.
   - When $x \neq y$, the two derivations cannot both use `take` (otherwise the head of $s$ would equal both $x$ and $y$). Hence at least one derivation uses `skip`, reducing directly to either $(xs, y :: ys)$ or $(x :: xs, ys)$ and bounded above by their maximum.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Subsequence relation $s \sqsubseteq xs$ | `Algorithms.LongestCommonSubsequence.IsSubseq` |
| Common subsequence $s \sqsubseteq xs \wedge s \sqsubseteq ys$ | `Algorithms.LongestCommonSubsequence.IsCommonSubseq` |
| DP length recurrence $\mathrm{lcsLen}(xs, ys)$ | `Algorithms.LongestCommonSubsequence.lcsLen` |
| DP witness extractor $\mathrm{lcsSeq}(xs, ys)$ | `Algorithms.LongestCommonSubsequence.lcsSeq` |
| Optimal substructure (equal heads) | `Algorithms.LongestCommonSubsequence.lcsLen_cons_eq` |
| Optimal substructure (distinct heads) | `Algorithms.LongestCommonSubsequence.lcsLen_cons_ne` |
| Witness soundness | `Algorithms.LongestCommonSubsequence.lcsSeq_sound` |
| Optimality over all common subsequences | `Algorithms.LongestCommonSubsequence.lcsLen_optimal` |
| Combined correctness theorem | `Algorithms.LongestCommonSubsequence.lcs_correct` |
