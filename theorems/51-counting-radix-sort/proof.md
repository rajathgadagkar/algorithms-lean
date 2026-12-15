# Theorem 51: Counting Sort & Radix Sort — Stability & Multi-Digit Correctness

## Historical Context

Non-comparison sorting algorithms break the $\Omega(n \log n)$ comparison lower bound by exploiting bounded integer keys. **Harold H. Seward** introduced **counting sort** and **least-significant-digit (LSD) radix sort** in his 1954 MIT Master's thesis (*"Information Sorting in the Application of Electronic Digital Computers to Business Operations"*), building on Herman Hollerith's 1890 tabulating-machine card-sorting technique. **Donald E. Knuth** (*The Art of Computer Programming, Vol. 3: Sorting and Searching*, Section 5.2.5) gave the canonical analysis of stability as the exact invariant enabling multi-digit radix sorting.

---

## Theorem Statement

Let $\alpha$ be an arbitrary record type with key function $k : \alpha \to \mathbb{N}$ bounded by $k(x) < B$. Define stable counting sort `countingSort B k xs` by concatenating buckets $b = 0, 1, \dots, B - 1$, where bucket $b$ is `xs.filter (fun x => k x == b)`. For base $B \ge 2$ and digit count $d$, define the $r$-th base-$B$ digit `digit B r x = (x / B ^ r) % B` and LSD radix sort `radixSort B d xs` as $d$ successive passes of `countingSort B (digit B r)` for $r = 0, 1, \dots, d - 1$.

1. **Counting Sort Correctness & Stability (`countingSort_sorted`, `countingSort_perm`, `countingSort_stable`):**
   - `countingSort B k xs` is sorted non-decreasingly under $k$.
   - If $\forall x \in xs,\, k(x) < B$, then `countingSort B k xs` is a permutation (`List.Perm`) of `xs`.
   - For every key $v < B$, filtering `countingSort B k xs` by $k(x) = v$ yields the exact same sublist in the exact same order as filtering `xs` by $k(x) = v$.
2. **Lexicographic Stability Lemma (`stable_sort_lex`, `countingSort_compose_lex`):**
   - If `xs` is sorted by $k_1$ and `ys` is a stable sort of `xs` by $k_2$, then `ys` is sorted under the lexicographic relation `lexLe k₂ k₁` (primary key $k_2$, tie-broken by $k_1$).
   - In particular, `countingSort B₂ k₂ (countingSort B₁ k₁ xs)` is sorted by `lexLe k₂ k₁`.
3. **LSD Radix Sort Correctness (`radixSort_perm`, `radixSort_sorted`):**
   - For any $B \ge 2$ and $d \in \mathbb{N}$, `radixSort B d xs` is a permutation of `xs`.
   - If $\forall x \in xs,\, x < B^d$, then `radixSort B d xs` is sorted in non-decreasing order ($\le$).

---

## Proof Overview

- **Bucket-Filter Algebra:** Stability follows by induction on $B$ using `List.filter_append` and disjointness of predicates $k(x) = b$ vs. $k(x) = v$. Permutation follows by proving `countingSortAux k xs B ~ xs.filter (k · < B)` using a disjoint-filter permutation lemma `filter_disjoint_perm`.
- **Lexicographic Stability:** Because `ys.filter (k₂ · == v) = xs.filter (k₂ · == v)` and filtering preserves `List.Pairwise`, every equal-$k_2$ bucket of `ys` inherits `Pairwise (k₁ · ≤ k₁ ·)` from `xs`. Combining this with `Pairwise (k₂ · ≤ k₂ ·) ys` yields `Pairwise (lexLe k₂ k₁) ys` by structural induction on `ys`.
- **Positional Base-$B$ Induction:** Using the arithmetic identity $x \bmod B^{r+1} = \mathrm{digit}_B(r, x) \cdot B^r + (x \bmod B^r)$, we prove by induction on $d$ that after $r$ passes the list is sorted by $x \bmod B^r$. Since $x < B^d$ implies $x \bmod B^d = x$, $d$ passes sort the list completely.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Counting Sort Stability | `Algorithms.CountingRadixSort.countingSort_stable` |
| Counting Sort Sortedness | `Algorithms.CountingRadixSort.countingSort_sorted` |
| Counting Sort Permutation | `Algorithms.CountingRadixSort.countingSort_perm` |
| Lexicographic Stability Lemma | `Algorithms.CountingRadixSort.stable_sort_lex` |
| Two-Pass Counting Sort Lexicographic Order | `Algorithms.CountingRadixSort.countingSort_compose_lex` |
| LSD Radix Sort Permutation | `Algorithms.CountingRadixSort.radixSort_perm` |
| LSD Radix Sort Sortedness | `Algorithms.CountingRadixSort.radixSort_sorted` |
