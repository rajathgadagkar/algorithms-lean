# Manacher's Algorithm: Palindrome-Box Symmetry & Linear-Time Mirroring

## Historical Context

Glenn Manacher published his linear-time palindrome-finding algorithm in 1975 (*A New Linear-Time "On-Line" Algorithm for Finding the Smallest Initial Palindrome of a String*, Journal of the ACM). By maintaining the rightmost known palindrome box $(C, R)$ centered at $C$ with right boundary $R$, Manacher's algorithm exploits reflective symmetry across $C$: for any center $i \in (C, R]$, its mirror $i' = 2C - i$ already has its maximal palindrome radius computed. Whenever the mirrored palindrome lies strictly inside the box, the radius at $i$ equals that at $i'$ with zero character comparisons; otherwise expansion resumes from $R$, advancing $R$ monotonically so that the total number of comparisons across the entire string is $O(n)$.

## Theorem Statement

Let $\alpha$ be an alphabet with decidable equality (`[DecidableEq α]`) and let `s : List α`.
- `CharMatch s i j` holds if `∃ a, s[i]? = some a ∧ s[j]? = some a`.
- `IsPalRad s c r` holds if `r ≤ c` and `∀ d ≤ r, CharMatch s (c - d) (c + d)`.
- `palRad s c` is the maximal palindrome radius centered at `c` (satisfying `IsPalRad s c (palRad s c)` for `c < s.length` and `¬ IsPalRad s c (palRad s c + 1)`).
- A pair `(C, R)` forms a *palindrome box* (`IsPalBox s C R`) if `C ≤ R` and `IsPalRad s C (R - C)`.

**Theorem (Manacher's Mirror Symmetry & Interior Exact Equality).**
Suppose `IsPalBox s C R`, `C < i ≤ R`, and let $i' = 2C - i$ be the mirror of $i$ across $C$.
1. **Box Mirror Equivalence (`palBox_mirror_charMatch_iff`):** For every offset $d \le R - i$,
   $$\mathrm{CharMatch}(s, i - d, i + d) \iff \mathrm{CharMatch}(s, i' - d, i' + d).$$
2. **Mirror Symmetry Lower Bound (`mirror_lower_bound`):**
   $$\min\bigl(\mathrm{palRad}(s, i'),\; R - i\bigr) \le \mathrm{palRad}(s, i).$$
3. **Interior Exact Equality (`mirror_interior_eq`):** If $\mathrm{palRad}(s, i') < R - i$, then
   $$\mathrm{palRad}(s, i) = \mathrm{palRad}(s, i')$$
   (zero character comparisons needed at index $i$).

## Proof Overview

- **Exact Characterization of `palRad` (`palRad_isPalRad`, `palRad_max`, `le_palRad`, `palRad_le`):** By induction on the fuel parameter of `palRadAux` (initialized to `c`, since a palindrome radius cannot exceed `c`), `palRad s c` is the unique maximal radius `r` satisfying `IsPalRad s c r` whenever `c < s.length`.
- **Pointwise Mirroring (`palBox_mirror_point`):** For any index $k \in [2C - R, R]$, writing $|k - C| \le R - C$ shows `CharMatch s k (2 * C - k)` directly from `IsPalRad s C (R - C)`.
- **Box Mirror Equivalence (`palBox_mirror_charMatch_iff`):** For any $d \le R - i$, both $i + d$ and $i - d$ lie in $[2C - R, R]$, with mirrors $i' - d$ and $i' + d$ respectively. Combining `palBox_mirror_point` at $i + d$ and $i - d$ with symmetry and transitivity of `CharMatch` yields the equivalence.
- **Mirror Symmetry Lower Bound (`mirror_lower_bound`):** For every $d \le \min(\mathrm{palRad}(s, i'), R - i)$, `palRad_isPalRad` at $i'$ gives `CharMatch s (i' - d) (i' + d)`, and `palBox_mirror_charMatch_iff` transfers this to `CharMatch s (i - d) (i + d)`. Applying `le_palRad` yields the lower bound.
- **Interior Exact Equality (`mirror_interior_eq`):** Let $r = \mathrm{palRad}(s, i') < R - i$. By `mirror_lower_bound`, $r \le \mathrm{palRad}(s, i)$. For the upper bound, since $r + 1 \le R - i \le 2C - i = i'$, if `IsPalRad s i (r + 1)` held, then `CharMatch s (i - (r + 1)) (i + (r + 1))` would transfer via `palBox_mirror_charMatch_iff` to `CharMatch s (i' - (r + 1)) (i' + (r + 1))`, yielding `IsPalRad s i' (r + 1)` and contradicting `palRad_max s i'`. Hence `palRad s i = r`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| In-bounds character equality | `CharMatch` |
| Palindrome radius predicate | `IsPalRad` |
| Palindrome box $(C, R)$ | `IsPalBox` |
| Maximal palindrome radius | `palRadAux`, `palRad` |
| Maximality characterization | `palRad_isPalRad`, `palRad_max`, `le_palRad`, `palRad_le` |
| Pointwise & paired mirror symmetry | `palBox_mirror_point`, `Algorithms.Manacher.palBox_mirror_charMatch_iff` |
| Mirror symmetry lower bound | `Algorithms.Manacher.mirror_lower_bound` |
| Interior exact equality (0 comparisons) | `Algorithms.Manacher.mirror_interior_eq` |
