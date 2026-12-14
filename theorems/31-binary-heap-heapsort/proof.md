# Binary Min-Heap & Heapsort Correctness

## Historical Context

The binary heap data structure and the Heapsort algorithm were introduced by J. W. J. Williams in 1964 (*"Algorithm 232: Heapsort"*, *Communications of the ACM*) and refined later that year by Robert W. Floyd (*"Algorithm 245: Treesort 3"*), who introduced linear-time bottom-up heap construction. Heapsort was the first comparison-based sorting algorithm to achieve worst-case $O(n \log n)$ time with $O(1)$ auxiliary space, and binary heaps remain the canonical implementation of priority queues in algorithms such as Dijkstra's shortest paths and Prim's minimum spanning tree.

In functional and mechanized settings, tree-structured binary min-heaps (including leftist, Braun, and skew heaps) share the same core heap-ordering invariant and yield clean inductive proofs of priority-queue operations and Heapsort correctness.

## Theorem Statement

Let `Heap` be the inductive type of binary trees over $\mathbb{N}$ (`empty | node v l r`), let `count x h` denote the multiplicity of `x` in `h`, let `mem x h` denote structural membership (`mem x h ↔ 0 < count x h`), and let `IsHeap h` assert that at every node `node v l r`, $v \le y$ for all $y \in l$ and $y \in r$, and both subtrees satisfy `IsHeap`.

Then:
1. **Merge Preservation (`merge_isHeap`, `merge_count`):**
   If $\mathrm{IsHeap}(h_1)$ and $\mathrm{IsHeap}(h_2)$, then $\mathrm{IsHeap}(\mathrm{merge}(h_1, h_2))$, and for every $x \in \mathbb{N}$,
   $$\mathrm{count}(x, \mathrm{merge}(h_1, h_2)) = \mathrm{count}(x, h_1) + \mathrm{count}(x, h_2).$$
2. **Insertion Correctness (`insert_isHeap`, `insert_count`):**
   If $\mathrm{IsHeap}(h)$, then $\mathrm{IsHeap}(\mathrm{insert}(x, h))$, and $\mathrm{count}(y, \mathrm{insert}(x, h)) = \mathbf{1}_{y=x} + \mathrm{count}(y, h)$.
3. **Minimum Query (`findMin_spec`):**
   If $\mathrm{IsHeap}(h)$ and $\mathrm{findMin}(h) = \mathrm{some}\, m$, then $\mathrm{mem}(m, h)$ and $\forall y,\, \mathrm{mem}(y, h) \implies m \le y$.
4. **Extract-Min Correctness (`deleteMin_spec`):**
   If $\mathrm{IsHeap}(h)$ and $\mathrm{deleteMin}(h) = \mathrm{some}(m, h')$, then $\mathrm{IsHeap}(h')$, $m$ is a minimum element of $h$, $\mathrm{count}(y, h) = \mathbf{1}_{y=m} + \mathrm{count}(y, h')$ for all $y$, and $\mathrm{size}(h') + 1 = \mathrm{size}(h)$.
5. **Heapsort Correctness (`heapSort_sorted`, `heapSort_count`):**
   For every input list $xs : \mathrm{List}\;\mathbb{N}$,
   $$\mathrm{Sorted}(\mathrm{heapSort}(xs)) \quad \text{and} \quad \forall x \in \mathbb{N},\; \mathrm{listCount}(x, \mathrm{heapSort}(xs)) = \mathrm{listCount}(x, xs).$$

## Proof Overview

- **Merge & Size Preservation:** `merge` compares the roots of two non-empty heaps, keeps the smaller root at the top, and recursively merges the remaining subtrees. Termination follows from the strict decrease of $\mathrm{size}(h_1) + \mathrm{size}(h_2)$. Functional induction on `merge` immediately establishes `size_merge`, `merge_count`, and `mem_merge`.
- **Heap Invariant:** In `merge_isHeap`, when $v_1 \le v_2$, transitivity of $\le$ ensures $v_1$ is $\le$ every key in the recursively merged subtree (which contains keys from $l_1$ and from $\mathrm{node}(v_2, l_2, r_2)$). `insert` and `deleteMin` inherit invariant and multiplicity preservation directly from `merge`.
- **Heapsort:** `fromList` folds `insert` over $xs$, yielding a valid min-heap with the exact multiplicities of $xs$. `toSortedList` repeatedly extracts the root and merges its children, terminating on `size h`. At each step, the next head $b$ of the recursive output must have positive count in `merge l r`, hence $\mathrm{mem}(b, l) \lor \mathrm{mem}(b, r)$, so the heap invariant guarantees $v \le b$. Thus `heapSort xs` is both sorted and multiplicity-preserving (a permutation of $xs$).

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.BinaryHeapHeapsort`) |
|---|---|
| Binary min-heap type & size | `Heap`, `size` |
| Membership & element multiplicity | `mem`, `count`, `mem_iff_count_pos` |
| Min-heap ordering invariant | `IsHeap` |
| Priority-queue operations | `merge`, `insert`, `findMin`, `deleteMin`, `fromList` |
| Heapsort pipeline | `toSortedList`, `heapSort`, `Sorted`, `listCount` |
| Merge & insert correctness | `merge_isHeap`, `merge_count`, `insert_isHeap`, `insert_count` |
| Min / extract-min specifications | `findMin_none_iff`, `findMin_spec`, `deleteMin_spec` |
| Heapsort correctness | `heapSort_sorted`, `heapSort_count` |
