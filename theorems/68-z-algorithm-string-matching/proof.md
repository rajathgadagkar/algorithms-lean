# Z-Algorithm: Z-Box Invariant & Linear-Time Exact String Matching

## Historical Context

The Z-algorithm—introduced and popularized by Dan Gusfield (*Algorithms on Strings, Trees, and Sequences*, 1997)—computes for every position $i$ of a string $s$ of length $n$ the length $Z[i]$ of the longest common prefix of $s$ and its suffix $s[i\ldots]$ in $O(n)$ worst-case time. By maintaining the rightmost known prefix-matching interval $[L, R]$ (the *Z-box*), each character inside $[L, R]$ reuses the previously computed value $Z[i - L]$ without re-examining matched characters, guaranteeing that the right endpoint $R$ never decreases and at most $2n$ character comparisons occur overall. Concatenating pattern and text with a sentinel character $P \mathbin{\Vert} [\mathrm{sep}] \mathbin{\Vert} T$ immediately yields a linear-time exact string matching algorithm.

## Theorem Statement

Let $\alpha$ be an alphabet with decidable equality (`[DecidableEq α]`) and let `s : List α`.
- `CharMatch s i j` holds if `∃ a, s[i]? = some a ∧ s[j]? = some a`.
- `lcp s i j` is the length of the longest common prefix of `s[i..]` and `s[j..]`, and `zVal s i = lcp s 0 i`.
- A pair `[L, R]` satisfies the *Z-box invariant* (`IsZBox s L R`) if `0 < L ≤ R < s.length` and `∀ d ≤ R - L, CharMatch s d (L + d)`.
- `MatchesAt P T pos` holds if `pos + P.length ≤ T.length` and `∀ d < P.length, P[d]? = T[pos + d]?`.

**Theorem (Z-Box Invariant & Exact String Matching).**
1. **Z-Box Lower Bound (`zBox_lower_bound`):** If `IsZBox s L R` and `L < i ≤ R`, then
   $$\min\bigl(\mathrm{zVal}(s, i - L),\; R - i + 1\bigr) \le \mathrm{zVal}(s, i).$$
2. **Z-Box Interior Equality (`zBox_interior_eq`):** If `IsZBox s L R`, `L < i ≤ R`, and `zVal s (i - L) < R - i + 1`, then
   $$\mathrm{zVal}(s, i) = \mathrm{zVal}(s, i - L)$$
   (zero character comparisons needed).
3. **Exact String Matching (`zVal_pattern_match_iff`, `zVal_pattern_match_iff_nonempty`):** If `sep ∉ T` and `pos ≤ T.length` (or if `0 < P.length` and `sep ∉ T`), then
   $$\mathrm{zVal}(P \mathbin{\Vert} [\mathrm{sep}] \mathbin{\Vert} T,\; |P| + 1 + \mathrm{pos}) = |P| \iff \mathrm{MatchesAt}(P, T, \mathrm{pos}).$$

## Proof Overview

- **Exact Characterization of `lcp` (`lcp_charMatch`, `lcp_not_charMatch`, `le_lcp`, `lcp_le`, `lcp_eq`):** By induction on the fuel parameter of `lcpAux`, `lcp s i j` is the unique $k$ such that `CharMatch s (i + d) (j + d)` for all $d < k$ and `¬ CharMatch s (i + k) (j + k)`.
- **Z-Box Lower Bound (`zBox_lower_bound`):** For any $d < \min(\mathrm{zVal}(s, i - L), R - i + 1)$, `lcp_charMatch` gives $s[d] = s[i - L + d]$, and since $i - L + d \le R - L$, the Z-box invariant gives $s[i - L + d] = s[L + (i - L + d)] = s[i + d]$. Transitivity yields `CharMatch s d (i + d)`, so `le_lcp` concludes.
- **Z-Box Interior Equality (`zBox_interior_eq`):** Letting $z = \mathrm{zVal}(s, i - L) < R - i + 1$, the Z-box invariant applies at offset $i - L + z \le R - L$, giving $s[i - L + z] = s[i + z]$. Hence `CharMatch s z (i + z)` would imply `CharMatch s z (i - L + z)`, contradicting `lcp_not_charMatch` for `zVal s (i - L)`. Thus `lcp_le` gives $\mathrm{zVal}(s, i) \le z$, matching the lower bound.
- **Exact String Matching (`zVal_pattern_match_iff`):** Writing $S = P \mathbin{\Vert} ([\mathrm{sep}] \mathbin{\Vert} T)$, indices $d < |P|$ index into $P$, index $|P|$ holds `sep`, and indices $|P| + 1 + k$ index into $T[k]$. If `MatchesAt P T pos`, all $d < |P|$ match while at $d = |P|$ we have $S[|P|] = \mathrm{sep} \notin T$, so `lcp_eq` gives $\mathrm{zVal}(S, |P| + 1 + \mathrm{pos}) = |P|$. Conversely, $\mathrm{zVal}(S, |P| + 1 + \mathrm{pos}) = |P|$ implies every $d < |P|$ matches and (when $|P| > 0$) $\mathrm{pos} + |P| \le |T|$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| In-bounds character match | `CharMatch` |
| Longest common prefix & Z-function | `lcpAux`, `lcp`, `zVal` |
| Z-box invariant $[L, R]$ | `IsZBox` |
| Exact pattern match predicate | `MatchesAt` |
| Z-box lower bound | `Algorithms.ZAlgorithm.zBox_lower_bound` |
| Z-box interior equality (0 comparisons) | `Algorithms.ZAlgorithm.zBox_interior_eq` |
| Exact string matching via Z-array | `Algorithms.ZAlgorithm.zVal_pattern_match_iff` |
| Non-empty pattern matching corollary | `Algorithms.ZAlgorithm.zVal_pattern_match_iff_nonempty` |
