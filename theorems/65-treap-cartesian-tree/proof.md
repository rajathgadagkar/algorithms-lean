# Treap / Cartesian Tree: Split-Merge Invariants & Structural Uniqueness

## Historical Context

Cartesian trees were introduced by Jean Vuillemin in 1980 (*"A Unifying Look at Data Structures"*, *Communications of the ACM*, 23(4):229–239), establishing that any sequence of `(key, priority)` pairs with distinct keys and distinct priorities determines a unique binary tree that is simultaneously a binary search tree on keys and a heap on priorities. Raimund Seidel and Cecilia R. Aragon (1989 / *Algorithmica* 1996, *"Randomized Search Trees"*) introduced the *treap* (tree + heap), assigning random priorities to keys so that the unique Cartesian tree shape is history-independent and achieves expected $O(\log n)$ height, with all updates expressible cleanly via `split` and `merge`.

## Theorem Statement

Let `Treap := empty | node l key prio r` store `(key, prio) : Nat × Nat` pairs, with pair membership `mem k p t`, key membership `memKey k t := ∃ p, mem k p t`, strict key-BST invariant `IsBST`, strict priority min-heap invariant `IsMinHeap`, combined invariant `IsTreap t := IsBST t ∧ IsMinHeap t`, and distinct-priorities invariant `DistinctPrios t := ∀ k₁ k₂ p, mem k₁ p t → mem k₂ p t → k₁ = k₂`.

Define `split x t`, `merge t₁ t₂`, `insert x p t`, and `delete x t`. Then:

1. **Split & Merge Invariants (`mem_split_left`, `mem_split_right`, `split_isTreap`, `mem_merge`, `merge_isTreap`):**
   - If `IsBST t`, then `mem k' p' (split x t).1 ↔ mem k' p' t ∧ k' < x` and `mem k' p' (split x t).2 ↔ mem k' p' t ∧ x ≤ k'`.
   - If `IsTreap t`, then both halves of `split x t` satisfy `IsTreap`.
   - For all `t₁, t₂`, `mem k p (merge t₁ t₂) ↔ mem k p t₁ ∨ mem k p t₂`.
   - If `IsTreap t₁`, `IsTreap t₂`, all keys of `t₁` are strictly less than all keys of `t₂`, and all priorities of `t₁` are disjoint from all priorities of `t₂`, then `IsTreap (merge t₁ t₂)`.
2. **Insert & Delete Correctness (`mem_insert`, `memKey_insert`, `insert_isTreap`, `mem_delete`, `memKey_delete`, `delete_isTreap`):**
   - If `IsBST t`, then `mem k' p' (insert x p t) ↔ (k' = x ∧ p' = p) ∨ (k' ≠ x ∧ mem k' p' t)` (so `memKey k' (insert x p t) ↔ k' = x ∨ memKey k' t`), and `mem k' p' (delete x t) ↔ k' ≠ x ∧ mem k' p' t` (so `memKey k' (delete x t) ↔ k' ≠ x ∧ memKey k' t`).
   - If `IsTreap t` and `DistinctPrios t`, then `delete x t` preserves both `IsTreap` and `DistinctPrios`; and if additionally `p` is fresh (`∀ k', ¬ mem k' p t`), then `insert x p t` also preserves both `IsTreap` and `DistinctPrios`.
3. **Cartesian Tree Structural Uniqueness (`cartesian_tree_unique`):**
   If `IsTreap t₁`, `IsTreap t₂`, and `∀ k p, mem k p t₁ ↔ mem k p t₂`, then `t₁ = t₂`.

## Proof Overview

- **Split & Merge:** Structural induction on `t` proves exact membership partitioning and preservation of `IsBST` and `IsMinHeap` for `split`. Functional induction on `merge` (terminating on `size t₁ + size t₂`) proves `mem_merge`, `merge_isBST` (using key separation), and `merge_isMinHeap` (using priority disjointness and transitivity of `<`).
- **Insert & Delete:** Both operations reduce to two `split`s (at `x` and `x + 1`) followed by `merge`s. Since `DistinctPrios t` combined with `IsBST t` guarantees that strictly key-separated halves have disjoint priorities, `insert_isTreap` and `delete_isTreap` follow directly from `split_isTreap` and `merge_isTreap`.
- **Cartesian Tree Uniqueness:** By structural induction on `t₁` (generalizing `t₂`). If both trees are non-empty, strict min-heap minimality forces the root `(k₁, p₁)` of `t₁` to equal the root `(k₂, p₂)` of `t₂` (otherwise `p₁ < p₂` and `p₂ < p₁`). The strict BST invariant then forces `l₁` and `l₂` to contain the exact same pairs with `k < k₁`, and `r₁` and `r₂` to contain the exact same pairs with `k₁ < k`, so the inductive hypotheses give `l₁ = l₂` and `r₁ = r₂`, hence `t₁ = t₂`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.TreapCartesianTree`) |
|---|---|
| Treap type, size & membership | `Treap`, `size`, `mem`, `memKey` |
| BST, min-heap, treap & distinct-priority invariants | `IsBST`, `IsMinHeap`, `IsTreap`, `DistinctPrios` |
| Split, merge, insert & delete | `split`, `merge`, `insert`, `delete` |
| Split & merge correctness | `mem_split_left`, `mem_split_right`, `split_isTreap`, `mem_merge`, `merge_isTreap` |
| Insert & delete correctness | `mem_insert`, `memKey_insert`, `insert_isTreap`, `mem_delete`, `memKey_delete`, `delete_isTreap` |
| Cartesian Tree structural uniqueness | `cartesian_tree_unique` |
