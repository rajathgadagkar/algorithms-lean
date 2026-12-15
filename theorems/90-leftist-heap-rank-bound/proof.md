# Leftist Heap: Rank Property & $O(\log n)$ Right-Spine Merge Bound

## Historical Context

Clark A. Crane introduced leftist trees (leftist heaps) in his 1972 Stanford Ph.D. thesis (*Linear Lists and Priority Queues as Balanced Binary Trees*), and Donald E. Knuth popularized them in *The Art of Computer Programming*, Vol. 3 (*Sorting and Searching*, Section 5.2.3). Unlike standard binary heaps, leftist heaps support merging two priority queues in $O(\log n_1 + \log n_2)$ worst-case time by maintaining the *leftist invariant*: at every node, the null-path length (rank) of the right child is at most that of the left child. Consequently, the right spine of any $n$-node leftist heap has length at most $\lfloor \log_2(n + 1) \rfloor$, and merging proceeds exclusively down the two right spines.

## Theorem Statement

Define the inductive binary tree `LHeap` whose internal nodes `.node r val left right` store a cached rank `r : Nat`, key `val : Nat`, and left/right subtrees.
- `rank t` returns `0` for `.empty` and `r` for `.node r _ _ _`.
- `size t` is the number of internal nodes; `count x t` is the multiplicity of key `x` in `t`.
- `IsHeap t` enforces min-heap ordering (`AllGe v l ∧ AllGe v r ∧ IsHeap l ∧ IsHeap r`).
- `IsLeftist t` enforces `rk = rank r + 1 ∧ rank r ≤ rank l ∧ IsLeftist l ∧ IsLeftist r`.
- `merge t₁ t₂` merges `t₁` and `t₂` recursively along their right spines using `makeNode` (which swaps children whenever `rank r > rank l`), and `mergeSteps t₁ t₂` counts its recursive calls.
- `insert x t := merge (.node 1 x .empty .empty) t` and `deleteMin (.node _ _ l r) := merge l r`.

1. **Leftist Rank Property (`leftist_rank_bound`):** For every leftist heap `t`,
   $$2^{\mathrm{rank}(t)} \le \mathrm{size}(t) + 1.$$
2. **Merge Invariant & Multiset Preservation (`merge_isLeftist`, `merge_isHeap`, `merge_count`):**
   - `IsLeftist t₁ → IsLeftist t₂ → IsLeftist (merge t₁ t₂)`,
   - `IsHeap t₁ → IsHeap t₂ → IsHeap (merge t₁ t₂)`,
   - `count x (merge t₁ t₂) = count x t₁ + count x t₂` (and analogously for `insert` and `deleteMin`).
3. **Right-Spine Merge Step Bound (`mergeSteps_le_rank_add`, `mergeSteps_exp_bound`):** For any leftist heaps `t₁` and `t₂`,
   $$\mathrm{mergeSteps}(t_1, t_2) \le \mathrm{rank}(t_1) + \mathrm{rank}(t_2) + 1,$$
   and hence
   $$2^{\mathrm{mergeSteps}(t_1, t_2) - 1} \le (\mathrm{size}(t_1) + 1)(\mathrm{size}(t_2) + 1),$$
   yielding $\mathrm{mergeSteps}(t_1, t_2) \le \lfloor \log_2(\mathrm{size}(t_1) + 1) \rfloor + \lfloor \log_2(\mathrm{size}(t_2) + 1) \rfloor + 1 = O(\log n_1 + \log n_2)$.

## Proof Overview

- **Leftist Rank Bound (`leftist_rank_bound`):** By structural induction on `t`. For `.empty`, $2^0 = 1 \le 0 + 1$. For `.node rk v l r`, `IsLeftist` gives `rk = rank r + 1` and `rank r ≤ rank l`, so monotonicity of $2^{(\cdot)}$ together with the induction hypotheses gives
  $$2^{\mathrm{rk}} = 2^{\mathrm{rank}(r)} + 2^{\mathrm{rank}(r)} \le 2^{\mathrm{rank}(l)} + 2^{\mathrm{rank}(r)} \le (\mathrm{size}(l) + 1) + (\mathrm{size}(r) + 1) = \mathrm{size}(\mathrm{node}) + 1.$$
- **Preservation Under `makeNode` and `merge` (`merge_isLeftist`, `merge_isHeap`, `merge_count`):** `makeNode v l r` compares `rank r ≤ rank l` and swaps children if needed, directly preserving `IsLeftist`, `AllGe`, `IsHeap`, and `count`. Well-founded induction on `size t₁ + size t₂` lifts these properties to `merge` (using `AllGe.mono` to transfer the smaller root key as a lower bound on the other heap), and immediate corollaries cover `insert` and `deleteMin`.
- **Right-Spine Step Bound (`mergeSteps_le_rank_add`, `mergeSteps_exp_bound`):** By induction on `size t₁ + size t₂`, each recursive call of `mergeSteps` descends into the right child of either `t₁` or `t₂`. Because `IsLeftist` guarantees `rank (.node r₁ v₁ l₁ ri₁) = rank ri₁ + 1` (and similarly for `t₂`), each step decreases `rank t₁ + rank t₂` by exactly $1$, bounding total calls by `rank t₁ + rank t₂ + 1`. Combining with `leftist_rank_bound` yields the exponential-form logarithmic bound `mergeSteps_exp_bound`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Leftist heap datatype | `LHeap`, `rank`, `size`, `count` |
| Min-heap & leftist invariants | `AllGe`, `IsHeap`, `IsLeftist` |
| Operations & step counter | `makeNode`, `merge`, `mergeSteps`, `insert`, `findMin`, `deleteMin` |
| Leftist rank bound ($2^{\mathrm{rank}(t)} \le \mathrm{size}(t) + 1$) | `Algorithms.LeftistHeap.leftist_rank_bound` |
| Merge invariant & count preservation | `Algorithms.LeftistHeap.merge_isLeftist`, `Algorithms.LeftistHeap.merge_isHeap`, `Algorithms.LeftistHeap.merge_count` |
| `insert` & `deleteMin` correctness | `insert_isLeftist`, `insert_isHeap`, `insert_count`, `deleteMin_isLeftist`, `deleteMin_isHeap`, `deleteMin_count` |
| Right-spine merge step bound | `Algorithms.LeftistHeap.mergeSteps_le_rank_add`, `Algorithms.LeftistHeap.mergeSteps_exp_bound` |
