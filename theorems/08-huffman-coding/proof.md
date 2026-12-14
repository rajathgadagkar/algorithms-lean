# Huffman Coding: Prefix-Free Optimality & Kraft's Inequality

## Historical Context

In 1949, Leon G. Kraft established **Kraft's Inequality** in his MIT master's thesis, characterizing the exact codeword-length constraint $\sum_i 2^{-\ell_i} \le 1$ for binary prefix-free codes. Three years later, in 1952, David A. Huffman (as a Ph.D. student in Robert Fano's information theory course at MIT) discovered a simple bottom-up greedy algorithm — **Huffman Coding** (*A Method for the Construction of Minimum-Redundancy Codes*, Proceedings of the IRE, Vol. 40, No. 9, pp. 1098–1101) — that constructs a prefix-free binary code minimizing the weighted external path length $\sum_i w_i \ell_i$ (expected codeword length) for any given symbol frequencies $w_1, \dots, w_n$.

## Theorem Statement

1. **Kraft's Inequality (Kraft 1949):** For any binary prefix-free code tree `t : PrefixTree α` (allowing unused branches) and any $D \ge \mathrm{maxDepth}(t)$, the scaled Kraft sum satisfies
   $$\sum_{\text{leaf } i} 2^{D - \mathrm{depth}(i)} \le 2^D$$
   (equivalently, $\sum_i 2^{-\mathrm{depth}(i)} \le 1$).
2. **Kraft's Equality for Full Binary Trees:** For any full binary code tree `t : CodeTree` and any $D \ge \mathrm{height}(t)$,
   $$\sum_{\text{leaf } i} 2^{D - \mathrm{depth}(i)} = 2^D.$$
3. **Sibling / Exchange Lemma (Huffman 1952):** Let $t$ be any full binary code tree whose leaf multiset is $w_1 :: w_2 :: \mathrm{rest}$ with $w_1 \le w_2 \le w$ for all $w \in \mathrm{rest}$. Then there exists a full binary tree $t_{\mathrm{merged}}$ with leaf multiset $(w_1 + w_2) :: \mathrm{rest}$ such that
   $$\mathrm{WPL}(t_{\mathrm{merged}}) + w_1 + w_2 \le \mathrm{WPL}(t).$$
4. **Huffman Merge WPL Identity:** If $\mathrm{sortNat}(ws) = w_1 :: w_2 :: \mathrm{rest}$, then
   $$\mathrm{WPL}(\mathrm{huffman}(ws)) = \mathrm{WPL}(\mathrm{huffman}((w_1 + w_2) :: \mathrm{rest})) + w_1 + w_2.$$
5. **Huffman Coding Optimality Theorem (Huffman 1952):** For every nonempty list of symbol weights `ws : List Nat`, `huffman ws`:
   - has the exact same leaf multiset as `ws`,
   - satisfies Kraft's equality $\mathrm{kraftSum}(h) = 2^h$, and
   - minimizes weighted external path length $\mathrm{WPL}(T) = \sum_i w_i \cdot \mathrm{depth}(i)$ over all full binary code trees $T$ with leaf multiset `ws`.

## Proof Overview

1. **Kraft's Inequality & Equality (`kraft_inequality`, `kraft_equality_full_tree`):** By structural induction on the tree starting at depth $d$ with $d + \mathrm{maxDepth}(t) \le D$, we show $\mathrm{kraftSumAux}(D, d, t) \le 2^{D - d}$ (with equality for full trees), using $2^{D-(d+1)} + 2^{D-(d+1)} = 2^{D-d}$ at internal nodes.
2. **Weighted External Path Length (`wplAtDepth_zero`):** We prove that the recursive definition $\mathrm{WPL}(\mathrm{node}\; l\; r) = \mathrm{WPL}(l) + \mathrm{WPL}(r) + \mathrm{weight}(l) + \mathrm{weight}(r)$ equals the explicit depth-weighted sum $\sum_i w_i \cdot \mathrm{depth}(i)$.
3. **Leaf-Swap Calculus & Sibling Exchange Lemma (`sibling_exchange_lemma`):** Using explicit root-to-leaf paths `Path := List Bool`, we prove `setAt_leaf_wpl` (replacing a leaf weight `old` by `new` at depth $d$ shifts `WPL` by $(new - old)\cdot d$) and `swapLeaves_props` (swapping a heavier leaf at greater depth with a lighter leaf at smaller depth preserves tree height and leaf multiset without increasing `WPL`). Given any tree $t$ with $\ge 2$ leaves, we locate a deepest sibling pair at depth $\mathrm{height}(t)$, swap $w_1$ and $w_2$ into those two sibling positions without increasing `WPL`, and collapse `node (leaf w1) (leaf w2)` into `leaf (w1 + w2)`, reducing `WPL` by exactly $w_1 + w_2$ (`collapse_wpl`).
4. **Forest WPL Decomposition & Induction (`huffmanLoop_wpl_flatten`, `huffman_merge_wpl`, `huffman_optimal`):** Because `huffmanLoop` makes merge decisions solely from subtree weights, flattening every tree in a forest to a leaf of equal weight produces an identical merge sequence while subtracting the sum of internal `WPL`s (`huffmanLoop_wpl_flatten`). This yields `huffman_merge_wpl`, and induction on `ws.length` completes the optimality proof.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.HuffmanCoding`) |
|---|---|
| General / full binary prefix-free trees | `PrefixTree`, `CodeTree` |
| Scaled Kraft sum & Kraft's inequality / equality | `kraft_inequality`, `kraft_equality_full_tree` |
| Weighted external path length | `CodeTree.wpl`, `CodeTree.wplAtDepth`, `CodeTree.wplAtDepth_zero` |
| Deepest sibling existence & leaf swapping | `CodeTree.exists_deepest_siblings`, `CodeTree.swapLeaves_props` |
| Sibling collapse identity | `CodeTree.collapse_wpl`, `CodeTree.collapse_count` |
| Sibling / Exchange Lemma | `sibling_exchange_lemma` |
| Huffman's greedy algorithm | `huffmanLoop`, `huffman` |
| Forest WPL decomposition & merge identity | `huffmanLoop_wpl_flatten`, `huffman_merge_wpl` |
| Huffman Coding Optimality Theorem | `huffman_optimal` |
