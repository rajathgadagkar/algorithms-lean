# Shellsort: $h$-Sorted Invariance & Total Correctness

## Historical Context

In 1959, Donald L. Shell introduced **Shellsort**, the first general-purpose sorting algorithm to break the quadratic $O(n^2)$ barrier of simple comparison sorts by repeatedly performing $h$-gapped insertion sorts across a decreasing sequence of gaps ending in $1$. A fundamental structural question immediately arose: does a subsequent $h$-sorting pass destroy the $k$-sortedness established by an earlier pass? In 1971, Vaughan Pratt (and independently Donald E. Knuth in *The Art of Computer Programming*, Vol. 3, Theorem 5.2.1K) proved the remarkable **Pratt–Knuth Invariance Theorem**: $h$-sorting a $k$-sorted array always leaves it $k$-sorted. This invariance explains why Shellsort's passes compose constructively and underpins Pratt's $O(n \log^2 n)$ gap sequence $\{2^p 3^q\}$.

## Theorem Statement

For a list `xs : List Nat` and gap `h : Nat`:
- `Sorted xs` holds iff `∀ i, i + 1 < xs.length → xs[i] ≤ xs[i + 1]`.
- `HSorted h xs` holds iff `∀ i, i + h < xs.length → xs[i] ≤ xs[i + h]`.
- `Perm xs ys` holds iff `∀ v, xs.count v = ys.count v`.
- `hSort h xs` sorts each residue class modulo `h` via insertion sort (and acts as the identity for `h = 0`).
- `shellSort gaps xs` folds `hSort` across the gap sequence `gaps`.

**Theorem (Shellsort $h$-Sorted Invariance & Total Correctness).**
1. *(Single-Pass Correctness)* For every $h > 0$ and list `xs`, `hSort h xs` is $h$-sorted (`HSorted h (hSort h xs)`) and is a permutation of `xs` (`Perm (hSort h xs) xs`).
2. *($1$-Sortedness Equivalence)* `HSorted 1 xs ↔ Sorted xs`.
3. *(Pratt–Knuth Invariance)* For all $h, k \in \mathbb{N}$ and any list `xs`, if `HSorted k xs` then `HSorted k (hSort h xs)`.
4. *(Total Correctness)* For any gap sequence `gaps` ending in `1` (`gaps.getLast? = some 1`) and any list `xs`, `shellSort gaps xs` is `Sorted` and a permutation of `xs`.

## Proof Overview

1. **Residue-Class Decomposition (`extractClass`, `hSort`):** For $h > 0$ and residue $m < h$, `extractClass h m xs` extracts elements at indices $m, m+h, m+2h, \dots$, and `hSort h xs` places element $i / h$ of `insertionSort (extractClass h (i % h) xs)` at index $i$.
2. **Single-Pass $h$-Sortedness & Permutation (`hSort_hSorted`, `hSort_perm`):** Indices $i$ and $i + h$ share residue $i \bmod h$ and have consecutive quotients $i / h$ and $i / h + 1$, so `insertionSort_sorted` directly implies `HSorted h (hSort h xs)`. For multiplicity preservation, snoc-induction (`list_snoc_ind`) proves `xs.count v = ∑_{m < h} (extractClass h m xs).count v`; since `extractClass h m (hSort h xs) = insertionSort (extractClass h m xs)` and insertion sort preserves element counts, `Perm (hSort h xs) xs` follows.
3. **Pratt–Knuth Invariance (`hSort_preserves_hSorted`):** Fix $i$ with $i + k < n$, let $A = \mathrm{extractClass}\;h\;(i \bmod h)\;\mathrm{xs}$, $B = \mathrm{extractClass}\;h\;((i+k) \bmod h)\;\mathrm{xs}$, $r = i / h$, $c = (i \bmod h + k) / h$ (so $(i + k) / h = r + c$), and $v = (\mathrm{insertionSort}\;B)[r + c]$. Using `countLE v` (the number of elements $\le v$):
   - By sortedness of $\mathrm{insertionSort}\;B$, $r + c + 1 \le \mathrm{countLE}\;v\;(\mathrm{insertionSort}\;B) = \mathrm{countLE}\;v\;B$.
   - Dropping the first $c$ elements of $B$ loses at most $c$ elements: $\mathrm{countLE}\;v\;B \le c + \mathrm{countLE}\;v\;(B.\mathrm{drop}\;c)$.
   - Since `xs` is $k$-sorted, $A[t] \le (B.\mathrm{drop}\;c)[t]$ pointwise for all $t < (B.\mathrm{drop}\;c).\mathrm{length}$, yielding $\mathrm{countLE}\;v\;(B.\mathrm{drop}\;c) \le \mathrm{countLE}\;v\;A = \mathrm{countLE}\;v\;(\mathrm{insertionSort}\;A)$.
   - Combining these inequalities gives $r + 1 \le \mathrm{countLE}\;v\;(\mathrm{insertionSort}\;A)$, which by sortedness of $\mathrm{insertionSort}\;A$ forces $(\mathrm{insertionSort}\;A)[r] \le v$.
4. **Shellsort Total Correctness (`shellSort_correct`):** Any gap sequence ending in `1` contains `1`; the `1`-sort pass establishes `HSorted 1`, Pratt–Knuth invariance preserves it through any remaining passes, and `hSort_perm` composes across the fold.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.ShellSort`) |
|---|---|
| Sorted & $h$-sorted predicates | `Sorted`, `HSorted` |
| Multiset permutation relation | `Perm` |
| Insertion sort & correctness | `insert`, `insertionSort`, `insertionSort_sorted`, `insertionSort_perm` |
| Residue class extraction & $h$-sort | `classLen`, `extractClass`, `hSort` |
| Shellsort over gap sequence | `shellSort` |
| (1) Single-pass $h$-sortedness & permutation | `hSort_hSorted`, `hSort_perm` |
| (2) Equivalence of $1$-sorted and sorted | `hSorted_one_iff_sorted` |
| (3) Pratt–Knuth invariance | `hSort_preserves_hSorted` |
| (4) Shellsort total correctness | `shellSort_perm`, `shellSort_sorted_of_mem_one`, `shellSort_correct` |
