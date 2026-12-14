# AVL Trees: Height Balance, Rotations & $O(\log n)$ Height Bound

## Historical Context

AVL trees were introduced in 1962 by Georgy Adelson-Velsky and Evgenii Landis (*"An Algorithm for the Organization of Information"*, *Doklady Akademii Nauk SSSR*), making them the first self-balancing binary search tree data structure in computer science. By enforcing that the heights of the left and right subtrees of every node differ by at most $1$ and restoring balance via single and double rotations after updates, AVL trees guarantee worst-case $O(\log n)$ height—and hence worst-case $O(\log n)$ search, insertion, and deletion—without randomization.

## Theorem Statement

Let `AVLTree` be the inductive type of binary trees over $\mathbb{N}$ (`empty | node l k r`), with computed height `height`, node count `size`, membership `mem`, strict BST invariant `IsBST`, and AVL balance invariant
$$\mathrm{IsAVL}(\mathsf{node}(l, k, r)) \iff |\mathrm{height}(l) - \mathrm{height}(r)| \le 1 \land \mathrm{IsAVL}(l) \land \mathrm{IsAVL}(r).$$
Let `fib` denote the Fibonacci sequence (`fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib (n + 1) + fib n`).

Then:
1. **Rotation Correctness (`rotateRight_isBST`, `rotateLeft_isBST`, `rotateLeftRight_isBST`, `rotateRightLeft_isBST`):**
   Every single and double rotation (and `balance`) preserves structural membership `mem` and the strict BST ordering invariant `IsBST`.
2. **Insertion Correctness (`mem_insert`, `insert_isBST`, `insert_isAVL_and_height`):**
   For every $t : \mathrm{AVLTree}$ and $x, y \in \mathbb{N}$:
   - $\mathrm{mem}(y, \mathrm{insert}(x, t)) \iff y = x \lor \mathrm{mem}(y, t)$.
   - If $\mathrm{IsBST}(t)$ then $\mathrm{IsBST}(\mathrm{insert}(x, t))$.
   - If $\mathrm{IsAVL}(t)$ then $\mathrm{IsAVL}(\mathrm{insert}(x, t))$ and $\mathrm{height}(t) \le \mathrm{height}(\mathrm{insert}(x, t)) \le \mathrm{height}(t) + 1$.
3. **Fibonacci Lower Bound (`avl_fib_lower_bound`):**
   For every AVL tree $t$ satisfying $\mathrm{IsAVL}(t)$,
   $$\mathrm{fib}(\mathrm{height}(t) + 2) \le \mathrm{size}(t) + 1 \quad \text{(i.e., } \mathrm{size}(t) \ge F_{h+2} - 1\text{)}.$$
4. **Logarithmic Height Bound (`avl_height_log_bound`):**
   For every AVL tree $t$ satisfying $\mathrm{IsAVL}(t)$,
   $$2^{\lfloor (\mathrm{height}(t) + 1)/2 \rfloor} \le \mathrm{size}(t) + 1,$$
   establishing $\mathrm{height}(t) = O(\log(\mathrm{size}(t) + 1))$.

## Proof Overview

- **Rotations & Rebalancing:** Single rotations (`rotateRight`, `rotateLeft`) preserve the in-order sequence of keys, hence preserve `mem` and `IsBST` by transitivity of $<$. Double rotations (`rotateLeftRight`, `rotateRightLeft`) compose two single rotations and inherit both properties.
- **AVL Invariant & Height Control:** `balance_isAVL_and_height` analyzes all four imbalance cases (LL, LR, RR, RL) when $|\mathrm{height}(l) - \mathrm{height}(r)| \le 2$ and both children are AVL. In every case, the resulting tree satisfies `IsAVL` and has height in $[\max(h_l, h_r),\, \max(h_l, h_r) + 1]$. Structural induction on $t$ then yields `insert_isAVL_and_height`.
- **Fibonacci & Logarithmic Bounds:** By structural induction on $t$, at $\mathsf{node}(l, k, r)$ with $h_l \ge h_r$ and $h_l = h + 1$, the balance condition implies $h_r \ge h$, so monotonicity of `fib` gives
  $$\mathrm{fib}(h + 4) = \mathrm{fib}(h + 3) + \mathrm{fib}(h + 2) \le (\mathrm{size}(l) + 1) + (\mathrm{size}(r) + 1) = \mathrm{size}(t) + 1.$$
  Combining this with the exponential growth lemma `pow2_le_fib` ($2^k \le F_{2k+1}$) immediately gives $2^{\lfloor(h+1)/2\rfloor} \le \mathrm{size}(t) + 1$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.AVLTreeBalance`) |
|---|---|
| AVL tree type, height & size | `AVLTree`, `height`, `size` |
| Membership, BST & AVL invariants | `mem`, `IsBST`, `IsAVL` |
| Single & double rotations | `rotateRight`, `rotateLeft`, `rotateLeftRight`, `rotateRightLeft` |
| Rebalancing & insertion | `balance`, `insert` |
| Rotation correctness | `mem_rotateRight`, `rotateRight_isBST`, `rotateLeft_isBST`, `rotateLeftRight_isBST`, `rotateRightLeft_isBST` |
| Insertion correctness | `mem_insert`, `insert_isBST`, `insert_isAVL_and_height`, `insert_isAVL` |
| Fibonacci & logarithmic bounds | `fib`, `avl_fib_lower_bound`, `pow2_le_fib`, `avl_height_log_bound` |
