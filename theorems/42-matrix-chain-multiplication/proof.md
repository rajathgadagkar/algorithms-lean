# Matrix Chain Multiplication: Optimal Parenthesization DP

## Historical Context

The matrix chain multiplication problem asks how to parenthesize a product of $n$ compatible matrices $A_i A_{i+1} \cdots A_j$ to minimize the total number of scalar multiplications. Because the number of full parenthesizations grows as the Catalan number $C_{n-1} = \Theta(4^n / n^{3/2})$, brute-force enumeration is exponential. S. S. Godbole (1973) presented the classic $O(n^3)$ interval dynamic programming algorithm (later popularized as a centerpiece of dynamic programming in Cormen, Leiserson, Rivest, and Stein, *Introduction to Algorithms*), exploiting optimal substructure over contiguous subchains $[i, j]$.

## Theorem Statement

Let $\mathrm{dim} : \mathbb{N} \to \mathbb{N}$ be a dimension function such that matrix $k$ has dimensions $\mathrm{dim}(k) \times \mathrm{dim}(k + 1)$.

Define binary parenthesization trees `ParenTree` with constructors `.leaf i` and `.node l r`, and the validity predicate `Covers t i j` meaning `t` is a valid full parenthesization of the subchain $[i, j]$ ($i \le j$):
- `Covers (.leaf i) i i`,
- `Covers (.node l r) i j` whenever $i \le k < j$, `Covers l i k`, and `Covers r (k + 1) j`.

Define the scalar multiplication cost `treeCost dim t`:
- $\mathrm{treeCost}(\mathrm{dim}, \mathrm{leaf}\ i) = 0$,
- $\mathrm{treeCost}(\mathrm{dim}, \mathrm{node}\ l\ r) = \mathrm{treeCost}(\mathrm{dim}, l) + \mathrm{treeCost}(\mathrm{dim}, r) + \mathrm{dim}(\mathrm{leftIdx}\ l) \cdot \mathrm{dim}(\mathrm{rightIdx}\ l + 1) \cdot \mathrm{dim}(\mathrm{rightIdx}\ r + 1)$.

Define the interval DP recurrence `mcmCost dim i j` and witness tree `mcmTree dim i j`:
- for $j \le i$: $\mathrm{mcmCost}(\mathrm{dim}, i, j) = 0$ and $\mathrm{mcmTree}(\mathrm{dim}, i, j) = \mathrm{leaf}\ i$;
- for $i < j$:
  $$\mathrm{mcmCost}(\mathrm{dim}, i, j) = \min_{i \le k < j} \Bigl(\mathrm{mcmCost}(\mathrm{dim}, i, k) + \mathrm{mcmCost}(\mathrm{dim}, k + 1, j) + \mathrm{dim}(i) \cdot \mathrm{dim}(k + 1) \cdot \mathrm{dim}(j + 1)\Bigr).$$

**Theorem (Global Optimality of Matrix Chain Multiplication DP).** For any dimension function $\mathrm{dim} : \mathbb{N} \to \mathbb{N}$ and indices $i \le j$:
1. **Witness Validity (`mcmTree_valid`):** `Covers (mcmTree dim i j) i j`.
2. **Cost Exactness (`mcmTree_cost`):** `treeCost dim (mcmTree dim i j) = mcmCost dim i j`.
3. **Global Optimality (`mcmCost_optimal`):** For every parenthesization tree `t` satisfying `Covers t i j`,
   $$\mathrm{mcmCost}(\mathrm{dim}, i, j) \le \mathrm{treeCost}(\mathrm{dim}, t).$$

## Proof Overview

- **Endpoint Consistency (`Covers.leftIdx_eq`, `Covers.rightIdx_eq`):** Structural induction on `Covers t i j` shows $\mathrm{leftIdx}(t) = i$ and $\mathrm{rightIdx}(t) = j$, so the root multiplication cost of `.node l r` splitting $[i, j]$ at $k$ is exactly $\mathrm{dim}(i) \cdot \mathrm{dim}(k + 1) \cdot \mathrm{dim}(j + 1)$.
- **Witness Validity & Exact Cost (`mcmTree_valid`, `mcmTree_cost`):** By strong induction on the interval length $d = j - i$, every candidate split tree `.node (mcmTree dim i k) (mcmTree dim (k + 1) j)` covers $[i, j]$ and has cost equal to the corresponding split term in `mcmCost`. Because `bestTreeOverRange` selects a tree of minimum `treeCost` (`bestTreeOverRange_cost`), `mcmTree dim i j` both covers $[i, j]$ and achieves `mcmCost dim i j`.
- **Global Optimality (`mcmCost_optimal`):** By structural induction on `Covers t i j`. For `.leaf i`, both costs are $0$. For `.node l r` splitting at $k \in [i, j - 1]$, the induction hypotheses give $\mathrm{mcmCost}(\mathrm{dim}, i, k) \le \mathrm{treeCost}(\mathrm{dim}, l)$ and $\mathrm{mcmCost}(\mathrm{dim}, k + 1, j) \le \mathrm{treeCost}(\mathrm{dim}, r)$; since `mcmCost dim i j` takes the minimum over all splits $k' \in [i, j - 1]$ (`minOverRange_le`), it is at most the split at $k$, hence $\le \mathrm{treeCost}(\mathrm{dim}, \mathrm{node}\ l\ r)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Parenthesization tree | `Algorithms.MatrixChainMultiplication.ParenTree` |
| Valid subchain coverage (`Covers t i j`) | `Algorithms.MatrixChainMultiplication.Covers` |
| Scalar multiplication cost | `Algorithms.MatrixChainMultiplication.treeCost` |
| Range minimum & best-tree selection | `minOverRange`, `bestTreeOverRange` |
| Interval DP recurrence | `Algorithms.MatrixChainMultiplication.mcmCost` |
| Witness tree construction | `Algorithms.MatrixChainMultiplication.mcmTree` |
| Witness validity theorem | `Algorithms.MatrixChainMultiplication.mcmTree_valid` |
| Witness cost exactness theorem | `Algorithms.MatrixChainMultiplication.mcmTree_cost` |
| Global optimality theorem | `Algorithms.MatrixChainMultiplication.mcmCost_optimal` |
