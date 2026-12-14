# Master Theorem for Divide-and-Conquer Recurrences

## Historical Context

The Master Theorem—introduced by Jon Bentley, Dorothea Haken, and James Saxe in 1980 ("A General Method for Solving Divide-and-Conquer Recurrences", *ACM SIGACT News*) and popularized by Cormen, Leiserson, Rivest, and Stein (*Introduction to Algorithms*)—provides a unified closed-form asymptotic cookbook for divide-and-conquer recurrences of the form
$$T(n) = a \, T(n/b) + f(n).$$
By comparing the rate of growth of the leaf work $a^{\log_b n} = n^{\log_b a}$ against the non-recursive combine work $f(n)$ at the root, the theorem classifies recurrences into three regimes: leaf-dominated (Case 1), balanced across all $\log_b n$ levels (Case 2), and root-dominated under a regularity condition (Case 3). It immediately yields the running times of binary search, merge sort, Karatsuba multiplication, Strassen matrix multiplication, and numerous geometric algorithms.

## Theorem Statement

Consider the exact recurrence at scales $n = b^k$ ($k \in \mathbb{N}$):
$$T(0) = c_0, \qquad T(k + 1) = a \cdot T(k) + f(b^{k+1}).$$
Define the non-leaf recursion-tree work $\mathrm{treeWork}(k) = \sum_{i=0}^{k-1} a^i f(b^{k-i})$. Then:

1. **Exact Recursion-Tree Expansion (`recursion_tree_expansion`):** For all $k \in \mathbb{N}$,
   $$T(k) = a^k c_0 + \sum_{i=0}^{k-1} a^i f(b^{k-i}).$$
2. **Case 1 — Leaf-Dominated (`master_case1`, `master_case1_poly`):**
   - *Ratio form:* If $q \cdot f(b^{j+1}) \le p \cdot a \cdot f(b^j)$ for all $j$ with $p < q$, then
     $$a^k c_0 \le T(k) \quad \text{and} \quad (q - p) \, T(k) \le \bigl((q - p) c_0 + p \, f(1)\bigr) a^k,$$
     establishing $T(b^k) = \Theta(a^k)$.
   - *Polynomial form:* If $f(b^j) \le C r^j$ for all $j \ge 1$ with $r < a$, then
     $$a^k c_0 \le T(k) \quad \text{and} \quad (a - r) \, T(k) \le \bigl((a - r) c_0 + C r\bigr) a^k.$$
3. **Case 2 — Balanced (`master_case2_exact`, `master_case2`):**
   - If $f(b^j) = c \, a^j$ for all $j \ge 1$, then $T(k) = a^k (c_0 + c k) = \Theta(a^k \log_b n)$.
   - More generally, if $c_1 a^j \le f(b^j) \le c_2 a^j$ for all $j \ge 1$, then
     $$a^k (c_0 + c_1 k) \le T(k) \le a^k (c_0 + c_2 k).$$
4. **Case 3 — Root-Dominated (`master_case3`, `master_case3_regularity`):**
   - If $q \cdot a \cdot f(b^j) \le p \cdot f(b^{j+1})$ for all $j$ with $p < q$ and $c_0 \le C f(1)$, then $f(b^k) \le T(k)$ for all $k \ge 1$ and
     $$(q - p) \, T(k) \le \bigl((q - p) C + q\bigr) f(b^k).$$
   - In particular, under the CLRS regularity condition $d \cdot a \cdot f(b^j) \le (d - 1) f(b^{j+1})$ ($d \ge 1$) with $c_0 \le f(1)$,
     $$f(b^k) \le T(k) \le (d + 1) f(b^k) \quad \text{for all } k \ge 1,$$
     establishing $T(b^k) = \Theta(f(b^k))$.

## Proof Overview

- **Recursion-Tree Expansion:** By induction on $k$, shifting the summation index yields $\mathrm{treeWork}(k+1) = a \cdot \mathrm{treeWork}(k) + f(b^{k+1})$, matching the recurrence directly.
- **Case 1:** In the ratio form, we prove the inductive invariant $(q - p)\,\mathrm{treeWork}(k) + p f(b^k) \le p a^k f(1)$: at step $k+1$, $(q-p) f(b^{k+1}) + p f(b^{k+1}) = q f(b^{k+1}) \le p a f(b^k)$, which factors out $a$ and applies the inductive hypothesis. In the polynomial form, we prove the exact telescoping identity $(a - r) \sum_{i=0}^{k-1} a^i r^{k-i} + r^{k+1} = r a^k$ in $\mathbb{N}$.
- **Case 2:** Direct induction on $k$ shows each of the $k$ recursion levels contributes work between $c_1 a^k$ and $c_2 a^k$, summing to $a^k(c_0 + c_i k)$.
- **Case 3:** Under regularity, we prove by induction that $(q - p)\,\mathrm{treeWork}(k) \le q f(b^k)$ and that $a^k f(1) \le f(b^k)$, bounding both the combine work and the leaf work by constant multiples of $f(b^k)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.MasterTheorem`) |
|---|---|
| Divide-and-conquer recurrence $T(b^k)$ | `T` |
| Finite sum $\sum_{i=0}^{k-1} g(i)$ and non-leaf work | `sumRange`, `treeWork` |
| Exact Recursion-Tree Expansion & universal lower bounds | `recursion_tree_expansion`, `T_ge_leaves`, `T_ge_root` |
| Case 1 (leaf-dominated: ratio & polynomial forms) | `master_case1`, `master_case1_poly` |
| Case 2 (balanced: exact & two-sided asymptotic forms) | `master_case2_exact`, `master_case2` |
| Case 3 (root-dominated: general & CLRS regularity forms) | `master_case3`, `master_case3_regularity`, `case3_root_dominates_leaves` |
