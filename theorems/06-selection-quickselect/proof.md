# Order Statistics & Quickselect Correctness

## Historical Context

In 1961, C. A. R. Hoare introduced **Quickselect** (*Algorithm 65: FIND*, Communications of the ACM, Vol. 4, No. 7, pp. 321–322) alongside Quicksort. Rather than sorting an entire array in $O(n \log n)$ time to extract the $k$-th smallest element (an *order statistic*), Quickselect partitions the input around a pivot and recurses into only the single partition that contains index $k$, achieving $O(n)$ expected running time with randomized pivot selection (and $O(n)$ worst-case time when combined with Blum–Floyd–Pratt–Rivest–Tarjan's median-of-medians pivot rule, 1973).

## Theorem Statement

Let `xs : List Nat` be any finite list of natural numbers and let `sort xs` denote its sorted permutation in non-decreasing order. Define 3-way (Dutch National Flag) Quickselect `quickselect k xs` by partitioning the tail around the head pivot $p$ into:
- `lt = rest.filter (· < p)` (elements strictly less than $p$),
- `eq = p :: rest.filter (· == p)` (elements equal to $p$),
- `gt = rest.filter (· > p)` (elements strictly greater than $p$),

and recursing into `lt` if $k < |\text{lt}|$, returning `some p` if $|\text{lt}| \le k < |\text{lt}| + |\text{eq}|$, or recursing into `gt` with index $k - |\text{lt}| - |\text{eq}|$ otherwise.

**Theorem (Hoare's Quickselect Total Correctness, 1961).**
1. *(Exact Correspondence)* For every $k \in \mathbb{N}$ and every list `xs : List Nat`:
   $$\mathrm{quickselect}(k, \mathrm{xs}) = (\mathrm{sort}(\mathrm{xs}))[k]?.$$
2. *(Order-Statistic Characterization)* For every $k < |\mathrm{xs}|$, letting $v = (\mathrm{sort}(\mathrm{xs}))[k]$:
   - $\mathrm{quickselect}(k, \mathrm{xs}) = \mathrm{some}\; v$,
   - $v \in \mathrm{xs}$,
   - $|\{x \in \mathrm{xs} : x < v\}| \le k$ and $|\{x \in \mathrm{xs} : x \le v\}| > k$,
   - there exist lists `left` and `right` such that $\mathrm{sort}(\mathrm{xs}) = \mathrm{left} \mathbin{+\!+} [v] \mathbin{+\!+} \mathrm{right}$, $|\mathrm{left}| = k$, every element of `left` is $\le v$, and every element of `right` is $\ge v$.

## Proof Overview

1. **Sortedness and Multiplicity Uniqueness:** We define insertion sort `sort : List Nat → List Nat` and prove it produces a `Sorted` list preserving every element's multiplicity (`count_sort`). We then prove `sorted_eq_of_count_eq`: any two `Sorted` lists of natural numbers with identical element counts are identically equal.
2. **3-Way Partition Decomposition (`sort_partition`):** For any pivot `p` and list `rest`, we prove
   $$\mathrm{sort}(p :: \mathrm{rest}) = \mathrm{sort}(\mathrm{lt}) \mathbin{+\!+} \mathrm{eq} \mathbin{+\!+} \mathrm{sort}(\mathrm{gt}).$$
   Both sides are `Sorted` (since every element of `sort lt` is $< p$, every element of `eq` equals $p$, and every element of `sort gt` is $> p$) and have identical element counts for every $z \in \mathbb{N}$, so equality follows from `sorted_eq_of_count_eq`.
3. **Strong Induction on List Length (`quickselect_eq_sort_getElem?`):** Termination of `quickselect` is certified by `lt.length ≤ rest.length < (p :: rest).length` and `gt.length ≤ rest.length < (p :: rest).length`. Using `sort_partition` and `List.getElem?_append_left`/`right`, each of the three branches of `quickselect` matches the corresponding segment of `sort (p :: rest)`.
4. **Order-Statistic Inequalities (`quickselect_correct`):** Since `sort` preserves filtered counts (`length_filter_sort`), the inequalities $|\{x \in \mathrm{xs} : x < v\}| \le k < |\{x \in \mathrm{xs} : x \le v\}|$ follow directly from the sorted-list index bounds (`sorted_filter_lt_le_index`, `sorted_filter_le_gt_index`), and the partition witnesses are `left = (sort xs).take k` and `right = (sort xs).drop (k + 1)`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.SelectionQuickselect`) |
|---|---|
| Sortedness predicate | `Sorted` |
| Insertion sort | `insert`, `sort` |
| 3-way Quickselect | `quickselect` |
| Uniqueness of sorted list by multiplicity | `sorted_eq_of_count_eq` |
| 3-way partition decomposition of `sort` | `sort_partition` |
| Exact index correspondence | `quickselect_eq_sort_getElem?` |
| Full order-statistic correctness theorem | `quickselect_correct` |
