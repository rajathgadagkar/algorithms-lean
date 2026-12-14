# Binary Search Trees: Ordering Invariant, Search, Insertion, Deletion & In-Order Sorting

## Historical Context

Binary Search Trees (BSTs) were independently introduced in 1960 by P. F. Windley (*"Trees, Forests and Rearranging"*, *The Computer Journal*) and by A. D. Booth and A. J. T. Colin (*"On the Efficiency of a New Method of Dictionary Construction"*, *Information and Control*), with early work also by Conway and Berners-Lee. BSTs provide one of the most fundamental ordered dictionary data structures in computer science, supporting dynamic lookup, insertion, deletion, and sorted enumeration.

The correctness of every BST operation—and of balanced descendants such as AVL trees, Red-Black trees, and splay trees—relies on the preservation of the strict binary search tree ordering invariant.

## Theorem Statement

Let `BST` be the inductive type of binary trees with natural-number keys (`empty | node l k r`), let `mem x t` denote structural membership, and let `IsBST t` assert that at every node `node l k r`, all keys in `l` are strictly less than `k`, all keys in `r` are strictly greater than `k`, and both subtrees satisfy `IsBST`.

Then for every `t : BST` with `IsBST t` and every `x, y : Nat`:
1. **Search Correctness (`search_correct`):**
   $$\mathrm{search}(x, t) = \mathrm{true} \iff \mathrm{mem}(x, t).$$
2. **Insertion Correctness (`insert_isBST`, `mem_insert`):**
   $$\mathrm{IsBST}(\mathrm{insert}(x, t)) \quad \text{and} \quad \mathrm{mem}(y, \mathrm{insert}(x, t)) \iff (y = x \lor \mathrm{mem}(y, t)).$$
3. **Deletion Correctness (`delete_isBST`, `mem_delete`):**
   $$\mathrm{IsBST}(\mathrm{delete}(x, t)) \quad \text{and} \quad \mathrm{mem}(y, \mathrm{delete}(x, t)) \iff (y \ne x \land \mathrm{mem}(y, t)).$$
4. **In-Order Traversal Sorting (`mem_inorder`, `inorder_strictlySorted`):**
   $$x \in \mathrm{inorder}(t) \iff \mathrm{mem}(x, t) \quad \text{and} \quad \mathrm{StrictlySorted}(\mathrm{inorder}(t)).$$

## Proof Overview

All four theorems proceed by structural induction on the binary tree `t`:
- **Search:** At `node l k r`, trichotomy on `x` vs. `k` directs the search to `l` (when `x < k`), `r` (when `k < x`), or returns `true` (when `x = k`). The strict ordering invariant rules out `x` appearing in the opposite subtree.
- **Insertion:** `mem_insert` holds unconditionally by structural induction. `insert_isBST` uses `mem_insert` to verify that every key in the modified left (or right) subtree remains strictly below (or above) `k`.
- **Deletion:** Deletion of the root key `k` replaces `k` with the minimum key `m` extracted from the right subtree via `deleteMin r`. The helper specification `deleteMin_spec` proves by induction on `r` that `deleteMin r = some (m, r')` preserves `IsBST`, ensures `m` is in `r` and `m ≤ y` for all `y ∈ r`, and removes exactly `m`. Because `k < m` and every key in `l` is `< k`, we get `y < m` for all `y ∈ l`, while `m < y` for all `y ∈ r'`.
- **In-Order Traversal:** `mem_inorder` equates list membership with tree membership. Combining `strictlySorted_cons` and `strictlySorted_append` with the BST bounds `∀ a ∈ l, a < k` and `∀ b ∈ r, k < b` yields `StrictlySorted (inorder l ++ (k :: inorder r))`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.BinarySearchTree`) |
|---|---|
| Binary tree type & membership | `BST`, `mem` |
| Strict BST ordering invariant | `IsBST` |
| Operations | `search`, `insert`, `deleteMin`, `delete`, `inorder` |
| Strictly increasing list predicate | `StrictlySorted` |
| Search correctness | `search_correct` |
| Insertion correctness | `mem_insert`, `insert_isBST` |
| Deletion correctness | `deleteMin_spec`, `mem_delete`, `delete_isBST` |
| In-order sorting | `mem_inorder`, `inorder_strictlySorted` |
