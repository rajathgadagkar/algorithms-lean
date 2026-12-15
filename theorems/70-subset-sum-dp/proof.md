# Subset Sum Dynamic Programming: Exact Decidability & Witness Reconstruction

## Historical Context

The Subset Sum problem—deciding whether a given multiset of non-negative integers contains a subset summing to a target value $T$—is one of Richard Karp's original 21 NP-complete problems (1972). Despite its NP-completeness in the binary encoding length of $T$, Richard Bellman's (1957) dynamic programming recurrence solves Subset Sum exactly in pseudo-polynomial time $O(n \cdot T)$ (CLRS, Chapter 35) and reconstructs an explicit witnessing subset whenever one exists.

## Theorem Statement

Define the order-preserving sublist relation `Sublist sub xs`, list sum `sumList : List Nat → Nat`, decision recurrence `subsetSumDP : List Nat → Nat → Bool`, and constructive witness extractor `subsetSumWitness : List Nat → Nat → Option (List Nat)`:
- $\mathrm{subsetSumDP}([], t) = (t == 0)$,
- $\mathrm{subsetSumDP}(x :: xs, t) = \mathrm{subsetSumDP}(xs, t) \lor \bigl(x \le t \land \mathrm{subsetSumDP}(xs, t - x)\bigr)$,
with `subsetSumWitness` returning `some []` at `([], 0)`, `none` at `([], t + 1)`, and either the exclusion witness or `x :: sub` for the inclusion witness.

**Theorem (Exact Decidability & Witness Reconstruction for Subset Sum DP).** For every `xs : List Nat` and `target : Nat`:
1. **Witness Soundness (`subsetSumWitness_sound`):** If `subsetSumWitness xs target = some sub`, then `Sublist sub xs ∧ sumList sub = target`.
2. **DP–Witness Synchronization (`subsetSumWitness_isSome_eq_dp`):** `(subsetSumWitness xs target).isSome = subsetSumDP xs target`.
3. **Exact Decidability (`subsetSumDP_iff`):** `subsetSumDP xs target = true ↔ ∃ sub, Sublist sub xs ∧ sumList sub = target`.
4. **Witness Existence Equivalence (`subsetSumWitness_isSome_iff`):** `(subsetSumWitness xs target).isSome = true ↔ ∃ sub, Sublist sub xs ∧ sumList sub = target`.

## Proof Overview

- **Witness Soundness (`subsetSumWitness_sound`):** By structural induction on `xs`, generalizing `target` and `sub`. At `[]`, `some []` is returned only when `target = 0`. At `x :: xs`, excluding `x` wraps the recursive sublist with `Sublist.cons x`, while including `x` (when `x ≤ target`) wraps it with `Sublist.cons2 x` and adds `x + (target - x) = target`.
- **DP–Witness Synchronization (`subsetSumWitness_isSome_eq_dp`):** By structural induction on `xs` (generalizing `target`), inspecting the `Option` outcomes of `subsetSumWitness xs target` and `subsetSumWitness xs (target - x)` aligns `.isSome` identically with the Boolean `||` and `&&` branches of `subsetSumDP`.
- **Completeness (`subsetSumDP_complete`):** By structural induction on the `Sublist sub xs` derivation: `nil` evaluates `0 == 0` to `true`; `cons x` hits the left disjunct `true || _`; `cons2 x` satisfies `x ≤ x + sumList sub'` and `(x + sumList sub') - x = sumList sub'`, hitting the right disjunct.
- **Equivalences (`subsetSumDP_iff`, `subsetSumWitness_isSome_iff`):** Soundness + synchronization give the forward direction, and `subsetSumDP_complete` gives the converse.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Order-preserving sublist relation | `Sublist` |
| Sum of list elements | `sumList` |
| Subset Sum DP decision function | `subsetSumDP` |
| Constructive witness extractor | `subsetSumWitness` |
| Witness soundness theorem | `Algorithms.SubsetSumDP.subsetSumWitness_sound` |
| DP–witness synchronization | `Algorithms.SubsetSumDP.subsetSumWitness_isSome_eq_dp` |
| Exact decidability equivalence | `Algorithms.SubsetSumDP.subsetSumDP_iff` |
| Witness existence equivalence | `Algorithms.SubsetSumDP.subsetSumWitness_isSome_iff` |
