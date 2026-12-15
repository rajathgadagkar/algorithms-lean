# Bloom Filter: Zero False Negatives, Union Homomorphism & Bit Bound

## Historical Context

Introduced by Burton H. Bloom in 1970 (*Space/Time Trade-offs in Hash Coding with Allowable Errors*, Communications of the ACM), the Bloom filter is a space-efficient probabilistic set-membership data structure. Using a bit array of size $m$ and $k$ hash functions $h_0, \dots, h_{k-1} : \alpha \to \{0, \dots, m - 1\}$, it supports $O(k)$ insertions and membership queries without storing the keys themselves. While hash collisions can produce false positives, the fundamental deterministic guarantees of a Bloom filter are that it never produces false negatives, is monotone under insertions, forms a join-semilattice homomorphism under bitwise union, and sets at most $\min(m, k \cdot |xs|)$ bits.

## Theorem Statement

Let $\alpha$ be a key type, let $k, m \in \mathbb{N}$, and let $h : \mathrm{Fin}\,k \to \alpha \to \mathrm{Fin}\,m$ be a family of $k$ hash functions.
- A Bloom filter is a bit array `BloomFilter m := Fin m → Bool`.
- `empty m` is the all-`false` bit array; `insert h bf x` sets bits `h j x` for all `j : Fin k`; `insertAll h xs` folds `insert h` over `xs` starting from `empty m`.
- `query h bf x` returns `true` iff `bf (h j x) = true` for all `j : Fin k`.
- `union bf₁ bf₂` is the bitwise OR `fun b => bf₁ b || bf₂ b`.
- `bitCount bf` counts the number of indices `b : Fin m` with `bf b = true`.

**Theorem (Bloom Filter Guarantees).**
1. **Zero False Negatives (`zero_false_negatives`):** For every list `xs : List α` and every `x ∈ xs`,
   $$\mathrm{query}(h, \mathrm{insertAll}(h, xs), x) = \mathrm{true}.$$
2. **Monotonicity (`query_mono`, `insert_mono`, `foldl_insert_mono`):** If `query h bf x = true`, then inserting any additional element `y` (or any list `ys`) preserves `query = true`.
3. **Union Homomorphism (`insertAll_append_eq_union`, `query_union_of_or`):**
   $$\mathrm{insertAll}(h, xs \mathbin{\Vert} ys) = \mathrm{union}\bigl(\mathrm{insertAll}(h, xs),\, \mathrm{insertAll}(h, ys)\bigr),$$
   and `query h bf₁ x = true ∨ query h bf₂ x = true → query h (union bf₁ bf₂) x = true`.
4. **Bit Saturation Bound (`bitCount_insertAll_le`):**
   $$\mathrm{bitCount}\bigl(\mathrm{insertAll}(h, xs)\bigr) \le \min\bigl(m,\; k \cdot |xs|\bigr).$$

## Proof Overview

- **Exact Bit Characterization (`insertHashes_apply`, `insert_apply`, `foldl_insert_apply`, `insertAll_apply`):** By structural induction on `r` (number of hashes) and `xs` (list of inserted keys), bit `b` is `true` in `insertAll h xs` if and only if $\exists x \in xs,\, \exists j : \mathrm{Fin}\,k,\, h\,j\,x = b$.
- **Zero False Negatives (`zero_false_negatives`):** For $x \in xs$ and any $j : \mathrm{Fin}\,k$, `insertAll_apply` immediately shows `insertAll h xs (h j x) = true`, so `allFin_eq_true_iff` yields `query h (insertAll h xs) x = true`.
- **Monotonicity (`query_mono`, `insert_mono`, `foldl_insert_mono`):** Since `insert` and `foldl (insert h)` only turn bits from `false` to `true`, pointwise implication `∀ b, bf₁ b = true → bf₂ b = true` preserves `query = true`.
- **Union Homomorphism (`insertAll_append_eq_union`, `query_union_of_or`):** By `funext` and `insertAll_apply`, a bit `b` is set in `insertAll h (xs ++ ys)` iff some `x ∈ xs ++ ys` hashes to `b`, which splits via `List.mem_append` into the disjunction of `insertAll h xs b = true` and `insertAll h ys b = true`. Union query soundness follows from `query_mono`.
- **Bit Saturation Bound (`bitCount_insertAll_le`):** Setting a single bit increases `countFin` by at most $1$ (`countFin_setBit_le`), so `insertHashes` adds at most $k$ bits (`bitCount_insert_le`), and folding over `xs` from `empty m` (which has `bitCount = 0`) sets at most $k \cdot |xs|$ bits. Combined with the trivial array bound `countFin_le : bitCount bf ≤ m`, we obtain `bitCount (insertAll h xs) ≤ min m (k * xs.length)`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Bloom filter bit array | `BloomFilter` |
| Finite quantifier & bit-count helpers | `anyFin`, `allFin`, `countFin` |
| Filter operations | `empty`, `setBit`, `insertHashes`, `insert`, `insertAll`, `query`, `union`, `bitCount` |
| Exact bit characterization | `insertAll_apply`, `query_eq_true_iff` |
| Zero false negatives | `Algorithms.BloomFilter.zero_false_negatives` |
| Monotonicity under insertions | `Algorithms.BloomFilter.query_mono`, `Algorithms.BloomFilter.insert_mono`, `Algorithms.BloomFilter.foldl_insert_mono` |
| Union homomorphism & query soundness | `Algorithms.BloomFilter.insertAll_append_eq_union`, `Algorithms.BloomFilter.query_union_of_or` |
| Bit saturation bound | `Algorithms.BloomFilter.bitCount_insertAll_le` |
