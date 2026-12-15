# Red-Black Trees: Okasaki Insertion & $2\log_2(n+1)$ Height Bound

## Historical Context

Red-black trees were introduced by Leonidas J. Guibas and Robert Sedgewick in 1978 (*"A Dichromatic Framework for Balanced Trees"*, *FOCS 1978*), building on Rudolf Bayer's symmetric binary B-trees (1972). In 1999, Chris Okasaki (*"Red-Black Trees in a Functional Setting"*, *Journal of Functional Programming*) gave an extraordinarily concise purely functional insertion algorithm that unifies all four rotation/recoloring cases into a single four-pattern `balance` function followed by recoloring the root black. Red-black trees guarantee worst-case height at most $2\log_2(n+1)$ while requiring only $O(1)$ rotations per insertion, making them one of the most widely deployed balanced search tree structures in systems software.

## Theorem Statement

Let `Color := red | black` and `RBTree := empty | node c l k r` over $\mathbb{N}$, with node count `size`, height `height`, membership `mem`, strict BST invariant `IsBST`, black-root predicate `isBlack`, and black-height Red-Black invariant `IsRB bh t` requiring:
- No red node has a red child;
- Every root-to-leaf path contains exactly `bh` black nodes (counting `empty` as black-height $0$).

Let `balance`, `ins`, `makeBlack`, and `insert x t := makeBlack (ins x t)` be Okasaki's insertion algorithm. Then:

1. **Exact Membership & BST Preservation (`mem_insert`, `insert_isBST`):**
   For every $t : \mathrm{RBTree}$ and $x, y \in \mathbb{N}$:
   - $\mathrm{mem}(y, \mathrm{insert}(x, t)) \iff y = x \lor \mathrm{mem}(y, t)$.
   - If $\mathrm{IsBST}(t)$ then $\mathrm{IsBST}(\mathrm{insert}(x, t))$.
2. **Red-Black Invariant Preservation (`insert_isRB`):**
   If $\mathrm{IsRB}(\mathit{bh}, t)$, then $\mathrm{insert}(x, t)$ is black-rooted (`isBlack (insert x t)`) and satisfies either $\mathrm{IsRB}(\mathit{bh}, \mathrm{insert}(x, t))$ or $\mathrm{IsRB}(\mathit{bh} + 1, \mathrm{insert}(x, t))$.
3. **Exponential Size Bound (`rb_size_bound`):**
   If $\mathrm{IsRB}(\mathit{bh}, t)$, then
   $$2^{\mathit{bh}} \le \mathrm{size}(t) + 1.$$
4. **Logarithmic Height Bound (`rb_height_le_two_bh_black`, `rb_height_log_bound`):**
   If $\mathrm{IsRB}(\mathit{bh}, t)$, then $\mathrm{height}(t) \le 2\cdot\mathit{bh}$ whenever $t$ is black-rooted (and $\mathrm{height}(t) \le 2\cdot\mathit{bh} + 1$ in general), and hence
   $$2^{\lfloor \mathrm{height}(t) / 2 \rfloor} \le \mathrm{size}(t) + 1.$$

## Proof Overview

- **Membership & BST Ordering:** `mem_balance` verifies that all four rotation cases of `balance` preserve the exact set of keys, and `balance_isBST` verifies by transitivity of $<$ that each rotation preserves `IsBST`. Structural induction on $t$ yields `mem_ins`, `ins_isBST`, and hence `mem_insert` and `insert_isBST`.
- **Red-Black Invariant via `NearlyRB`:** We introduce `NearlyRB bh t`, which coincides with `IsRB bh t` for empty and black-rooted trees, and allows a single red-red violation at a red root (requiring only that both subtrees satisfy `IsRB bh`). We prove `balance_isRB_left` and `balance_isRB_right`: balancing a black node with one `NearlyRB bh` child and one `IsRB bh` child resolves any red-red violation via Okasaki's 4 patterns and restores `IsRB (bh + 1)`. Structural induction (`ins_rb_aux`) shows `ins x t` produces a `NearlyRB bh` tree (and an `IsRB bh` tree whenever `t` is black); `makeBlack` then restores a black root while either keeping `bh` or incrementing it to `bh + 1`.
- **Size & Height Bounds:** `rb_size_bound` proceeds by structural induction: at a black node of black-height $\mathit{bh}' + 1$, both subtrees have size at least $2^{\mathit{bh}'} - 1$, summing to $2^{\mathit{bh}'+1} - 1$. `rb_height_bound_aux` simultaneously bounds black-rooted height by $2\cdot\mathit{bh}$ and general height by $2\cdot\mathit{bh} + 1$. Combining $\lfloor \mathrm{height}(t)/2 \rfloor \le \mathit{bh}$ with monotonicity of $2^{(\cdot)}$ yields `rb_height_log_bound`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.RedBlackTreeHeight`) |
|---|---|
| Colors, tree type, size & height | `Color`, `RBTree`, `size`, `height` |
| Membership & strict BST invariant | `mem`, `IsBST` |
| Black-root & Red-Black invariants | `isBlack`, `IsRB`, `NearlyRB` |
| Okasaki rebalancing & insertion | `balance`, `ins`, `makeBlack`, `insert` |
| Membership & BST preservation | `mem_balance`, `mem_ins`, `mem_insert`, `balance_isBST`, `ins_isBST`, `insert_isBST` |
| Red-Black invariant preservation | `balance_isRB_left`, `balance_isRB_right`, `ins_rb_aux`, `insert_isRB` |
| Exponential size & height bounds | `rb_size_bound`, `rb_height_bound_aux`, `rb_height_le_two_bh_black`, `rb_height_le_two_bh_plus_one`, `rb_height_log_bound` |
