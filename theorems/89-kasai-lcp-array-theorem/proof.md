# Kasai's LCP Array Theorem: Linear-Time $\mathrm{LCP}[r_{i+1}] \ge \mathrm{LCP}[r_i] - 1$ Bound

## Historical Context

Toru Kasai, Gunho Lee, Hiroki Arimura, Setsuo Arikawa, and Kunsoo Park published their linear-time Longest Common Prefix (LCP) array construction algorithm in 2001 (*Linear-Time Longest-Common-Prefix Computation in Suffix Arrays and Its Applications*, CPM 2001). Given a string $s$ of length $n$ together with its suffix array $\mathrm{SA}$ and inverse rank array $\mathrm{Rank}$, computing the adjacent LCP values naively requires $O(n^2)$ character comparisons. Kasai et al. observed that traversing suffixes in text order $i = 0, 1, \dots, n - 1$ guarantees that the LCP between suffix $i + 1$ and its immediate suffix-array predecessor drops by at most $1$ relative to the LCP for suffix $i$. Maintaining this lower bound $h$ across iterations bounds the total number of character comparisons by $2n$.

## Theorem Statement

Let $s : \mathrm{List}\,\mathbb{N}$ be a string of length $n = |s|$, with suffixes $\mathrm{suffix}(s, i) = s.\mathrm{drop}\,i$, strict lexicographic order `lexLt`, and longest common prefix length `lcp`. Let `vsa : ValidSuffixArray s` consist of bijective arrays $\mathrm{SA}, \mathrm{Rank} : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ (`rank_sa`, `sa_rank`) such that $r_1 < r_2 \implies \mathrm{lexLt}(\mathrm{suffix}(s, \mathrm{SA}(r_1)), \mathrm{suffix}(s, \mathrm{SA}(r_2)))$. Define the adjacent LCP array
$$\mathrm{lcpAt}(r) = \begin{cases} \mathrm{lcp}\bigl(\mathrm{suffix}(s, \mathrm{SA}(r)),\; \mathrm{suffix}(s, \mathrm{SA}(r + 1))\bigr) & \text{if } r + 1 < n, \\ 0 & \text{otherwise.} \end{cases}$$

1. **Three-String LCP Identity (`lcp_eq_min_of_lexLt`):** For any strings $u <_{\mathrm{lex}} v <_{\mathrm{lex}} w$,
   $$\mathrm{lcp}(u, w) = \min\bigl(\mathrm{lcp}(u, v),\; \mathrm{lcp}(v, w)\bigr).$$
2. **LCP Range Minimum Lemma (`lcp_range_min_iff`):** For any ranks $a < b$ in `Fin n`,
   $$\mathrm{lcp}\bigl(\mathrm{suffix}(s, \mathrm{SA}(a)),\; \mathrm{suffix}(s, \mathrm{SA}(b))\bigr) = \min_{a \le k < b} \mathrm{lcpAt}(k).$$
3. **Kasai's Key Inequality (`kasai_lcp_step_bound`):** For any text index $i$ with $i + 1 < n$ and $\mathrm{Rank}(i) > 0$,
   $$\mathrm{lcpAt}(\mathrm{Rank}(i) - 1) - 1 \le \mathrm{lcpAt}(\mathrm{Rank}(i + 1) - 1).$$
4. **Linear-Time $2n$ Comparison Bound (`kasai_linear_comparisons`):** Letting $\mathrm{kasaiLcp}(i) = \mathrm{lcpAt}(\mathrm{Rank}(i) - 1)$ if $\mathrm{Rank}(i) > 0$ else $0$, the total number of successful character-match extensions across $i = 0, \dots, n - 1$ is at most $n$, and the total number of character comparisons (extensions plus at most one mismatch per step) is at most $2n$.

## Proof Overview

- **Lexicographic Order & Three-String LCP Identity (`lexLt_irrefl`, `lexLt_trans`, `lcp_eq_min_of_lexLt`):** Structural induction on the derivation of `lexLt u v` and case analysis on `lexLt v w` shows that the first mismatch between $u$ and $w$ occurs at the earlier of the first mismatch between $u, v$ and between $v, w$, giving $\mathrm{lcp}(u, w) = \min(\mathrm{lcp}(u, v), \mathrm{lcp}(v, w))$.
- **LCP Range Minimum Lemma (`lcp_range_min`, `lcp_range_min_iff`):** Induction on $d = b - a - 1$ splits the interval $[a, b)$ at $m = b - 1$ and applies `lcp_eq_min_of_lexLt` to $(\mathrm{SA}(a), \mathrm{SA}(m), \mathrm{SA}(b))$.
- **Kasai's Key Inequality (`kasai_lcp_step_bound`):** Let $j = \mathrm{SA}(\mathrm{Rank}(i) - 1)$ and $h = \mathrm{lcp}(\mathrm{suffix}(s, j), \mathrm{suffix}(s, i))$. If $h \le 1$ then $h - 1 = 0$ holds trivially. Otherwise $h \ge 2$, which implies $j + 1 < n$ (since $h \le n - j$). Because $\mathrm{suffix}(s, j) <_{\mathrm{lex}} \mathrm{suffix}(s, i)$ and their first characters agree, dropping the first character preserves lexicographic order (`lexLt_drop_one_of_lcp_pos`), so $\mathrm{Rank}(j + 1) < \mathrm{Rank}(i + 1)$ (`rank_lt_of_lexLt`). Applying `lcp_sub_one_le_lcp_drop_one` and the LCP Range Minimum Lemma at $k = \mathrm{Rank}(i + 1) - 1$ gives
  $$h - 1 \le \mathrm{lcp}(\mathrm{suffix}(s, j + 1), \mathrm{suffix}(s, i + 1)) \le \mathrm{lcpAt}(\mathrm{Rank}(i + 1) - 1).$$
- **Amortized $2n$ Bound (`kasaiLcp_step`, `totalExtensions_le_prefix`, `kasai_linear_comparisons`):** Extending Kasai's step inequality to `kasaiLcp` (noting that $\mathrm{Rank}(i + 1) = 0$ forces $\mathrm{kasaiLcp}(i) \le 1$), telescoping induction shows $\sum_{t=0}^{k} \mathrm{kasaiExtensions}(t) \le \mathrm{kasaiLcp}(k) + k$. At $k = n - 1$, `kasaiLcp_le_remaining` gives $\mathrm{kasaiLcp}(n - 1) \le 1$, so total extensions are at most $n$ and total comparisons are at most $2n$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Strict lexicographic order on `List Nat` | `lexLt`, `lexLt_irrefl`, `lexLt_trans` |
| Longest common prefix length | `lcp`, `lcp_comm`, `lcp_le_left`, `lcp_le_right` |
| Three-string LCP identity | `Algorithms.KasaiLCP.lcp_eq_min_of_lexLt` |
| Suffixes & valid suffix array `(SA, Rank)` | `suffix`, `ValidSuffixArray`, `rank_lt_of_lexLt` |
| Adjacent LCP array | `lcpAt`, `lcpAt_eq` |
| LCP Range Minimum Lemma | `lcp_range_min`, `Algorithms.KasaiLCP.lcp_range_min_iff` |
| Kasai's key inequality | `Algorithms.KasaiLCP.kasai_lcp_step_bound`, `Algorithms.KasaiLCP.kasaiLcp_step` |
| Amortized $2n$ comparison bound | `kasaiExtensions`, `totalExtensions`, `totalComparisons`, `Algorithms.KasaiLCP.kasai_linear_comparisons` |
