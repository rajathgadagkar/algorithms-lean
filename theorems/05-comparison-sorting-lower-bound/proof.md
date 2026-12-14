# Information-Theoretic $\Omega(n \log n)$ Lower Bound for Comparison Sorting

## Historical Context

The information-theoretic lower bound for comparison-based sorting is one of the cornerstone results of algorithm design and analysis. Lester R. Ford Jr. and Selmer M. Johnson studied the minimum number of comparisons required to sort $n$ elements in their landmark 1959 paper *"A Tournament Problem"*, and Donald Knuth gave the definitive exposition using binary comparison decision trees in *The Art of Computer Programming*, Volume 3 (*Sorting and Searching*, 1973). Any deterministic comparison-based sorting algorithm must distinguish all $n!$ possible input orderings using binary comparisons, forcing worst-case height at least $\lceil \log_2(n!) \rceil = \Omega(n \log n)$—matching the $O(n \log n)$ upper bound of Merge Sort up to constant factors.

## Theorem Statement

Model a comparison-based sorting algorithm as a binary **decision tree** `t : DecisionTree α`, where internal nodes `branch i j l r` query a binary comparison oracle `cmp i j` and leaves `leaf out` emit an output. Let `depth t` be the height (worst-case number of comparisons) and `leaves t` be the number of leaves of `t`.

Say that `t : DecisionTree (List Nat)` is a **valid comparison sorter for length-$n$ arrays** (`ValidSorter n t`) if for every permutation $p$ of $\{0, 1, \dots, n-1\}$, evaluating `t` against the comparison oracle $\mathrm{cmp}_p(i, j) \equiv [p[i] \le p[j]]$ produces a list $\pi$ of $n$ valid indices ($< n$) such that indexing $p$ by $\pi$ yields $[0, 1, \dots, n-1]$.

Then:
1. **Binary Tree Leaf Bound**: For every decision tree `t`,
   $$\mathrm{leaves}(t) \le 2^{\mathrm{depth}(t)}.$$
2. **Distinguishability Bound**: If `t` outputs pairwise distinct values on $m$ comparison oracles, then
   $$m \le 2^{\mathrm{depth}(t)}.$$
3. **Factorial Permutation Count**: The list `allPerms n` enumerates exactly $n!$ pairwise distinct permutations of $\{0, \dots, n-1\}$.
4. **Comparison Sorting Lower Bound (Factorial Form)**: Every valid comparison sorter `t` for $n$ elements satisfies
   $$n! \le 2^{\mathrm{depth}(t)}.$$
5. **Stirling-Style $\Omega(n \log n)$ Lower Bound**: For every $n \in \mathbb{N}$ and every valid comparison sorter `t` for $n$ elements,
   $$\left\lfloor \frac{n}{2} \right\rfloor^{\lfloor n/2 \rfloor} \le n! \le 2^{\mathrm{depth}(t)},$$
   whence $\mathrm{depth}(t) \ge \lfloor n/2 \rfloor \log_2 \lfloor n/2 \rfloor = \Omega(n \log n)$.

## Proof Overview

- **Leaf Bound (`leaves_le_pow_depth`)**: By structural induction on `t`. For a branch with subtrees $l, r$, $\mathrm{leaves}(l) + \mathrm{leaves}(r) \le 2^{\mathrm{depth}(l)} + 2^{\mathrm{depth}(r)} \le 2^{\max(\mathrm{depth}(l), \mathrm{depth}(r))} + 2^{\max(\mathrm{depth}(l), \mathrm{depth}(r))} = 2^{1 + \max(\mathrm{depth}(l), \mathrm{depth}(r))}$.
- **Pigeonhole / Distinguishability (`distinguish_le_pow_depth`)**: We prove the list pigeonhole principle `nodup_length_le_of_subset` (if `Nodup xs` and `xs ⊆ ys`, then `xs.length ≤ ys.length`, via erasing matched elements one by one). Since `eval t cmp ∈ leafOutputs t` and `(leafOutputs t).length = leaves t`, any $m$ inputs yielding distinct outputs satisfy $m \le \mathrm{leaves}(t) \le 2^{\mathrm{depth}(t)}$.
- **Exact Permutation Enumeration (`allPerms`)**: Defined recursively by inserting $n$ into all $n + 1$ positions of each permutation in `allPerms n`. Length is $n!$ by induction; pairwise distinctness (`nodup_allPerms`) follows because filtering out $n$ recovers the parent permutation uniquely, and within `insertAll n p` the position of $n$ uniquely distinguishes all $n+1$ results.
- **Injectivity of Valid Sorters (`validSorter_inj`)**: If a valid sorter outputs the same index list $\pi$ on two permutations $p, q \in \mathrm{allPerms}\;n$, then $\pi.\mathrm{map}(p[\cdot]) = [0, \dots, n-1]$ implies `Nodup π`. Since $|\pi| = n$ and all entries are $< n$, the pigeonhole principle forces every $j < n$ to appear in $\pi$, whence $p[j] = q[j]$ for all $j < n$, so $p = q$. Combining with `distinguish_le_pow_depth` gives $n! \le 2^{\mathrm{depth}(t)}$.
- **Stirling-Style Bound (`pow_half_le_factorial`)**: By induction on $b$, $a! \cdot a^b \le (a + b)!$. Setting $a = b = k = \lfloor n/2 \rfloor$ and using $1 \le k!$ and $2k \le n$ gives $k^k \le k! \cdot k^k \le (2k)! \le n! \le 2^{\mathrm{depth}(t)}$.

## Lean 4 Formalization Mapping

| Mathematical Concept / Result | Lean 4 Declaration (`Algorithms.ComparisonSortingLowerBound`) |
|---|---|
| Binary comparison decision tree | `DecisionTree`, `depth`, `leaves`, `eval`, `leafOutputs` |
| Binary tree leaf bound $\mathrm{leaves}(t) \le 2^{\mathrm{depth}(t)}$ | `leaves_le_pow_depth` |
| Duplicate-free lists & pigeonhole principle | `Nodup`, `eraseFirst`, `nodup_length_le_of_subset` |
| Distinguishability bound $m \le 2^{\mathrm{depth}(t)}$ | `distinguish_le_pow_depth` |
| Factorial & enumeration of all $n!$ permutations | `factorial`, `insertAll`, `allPerms`, `length_allPerms`, `nodup_allPerms` |
| Valid comparison sorter & injectivity | `cmpOfList`, `ValidSorter`, `validSorter_inj` |
| Factorial lower bound $n! \le 2^{\mathrm{depth}(t)}$ | `comparison_sorting_lower_bound` |
| Stirling-style bound $\lfloor n/2 \rfloor^{\lfloor n/2 \rfloor} \le n!$ | `factorial_mul_pow_le`, `pow_half_le_factorial` |
| $\Omega(n \log n)$ lower bound $\lfloor n/2 \rfloor^{\lfloor n/2 \rfloor} \le 2^{\mathrm{depth}(t)}$ | `comparison_sorting_lower_bound_stirling` |
