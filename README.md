# Algorithms in Lean 4

[![Verify Lean 4 Algorithm Proofs](https://github.com/rajathgadagkar/algorithms-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/rajathgadagkar/algorithms-lean/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![Verified Theorems](https://img.shields.io/badge/Verified_Algorithms-50-brightgreen.svg)](#results-by-domain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Formally verified proofs of classic algorithms and data structures in pure Lean 4.**

**Author:** Rajath Gadagkar

This repository is a companion to [`complexity-theory-lean`](https://github.com/rajathgadagkar/complexity-theory-lean) and [`conjectures`](https://github.com/rajathgadagkar/conjectures). Every entry pairs a **zero-`sorry`, zero-external-dependency Lean 4 formalization** (no Mathlib, no `native_decide`, no custom axioms, checked strictly against standard core axioms) with a human-readable mathematical walkthrough (`proof.md`), an exact kernel axiom audit (`audit.md`), and a standalone typeset paper (`paper.tex` / `paper.pdf`), all automatically verified on every push via [GitHub Actions](.github/workflows/verify.yml).

---

## Results by Domain

| Domain | Count | Jump to Section |
| :--- | :---: | :--- |
| Sorting, Searching & Order Statistics | 6 | [Sorting, Searching & Order Statistics](#1-sorting-searching--order-statistics) |
| Greedy Algorithms & Matroids | 4 | [Greedy Algorithms & Matroids](#2-greedy-algorithms--matroids) |
| Dynamic Programming & Sequence Optimization | 7 | [Dynamic Programming & Sequence Optimization](#3-dynamic-programming--sequence-optimization) |
| Graph Algorithms, Shortest Paths & Spanning Trees | 9 | [Graph Algorithms, Shortest Paths & Spanning Trees](#4-graph-algorithms-shortest-paths--spanning-trees) |
| Network Flows & Matching Theory | 3 | [Network Flows & Matching Theory](#5-network-flows--matching-theory) |
| Data Structures & Amortized Analysis | 6 | [Data Structures & Amortized Analysis](#6-data-structures--amortized-analysis) |
| Divide & Conquer and Number-Theoretic Algorithms | 6 | [Divide & Conquer and Number-Theoretic Algorithms](#7-divide--conquer-and-number-theoretic-algorithms) |
| String & Streaming Algorithms | 3 | [String & Streaming Algorithms](#8-string--streaming-algorithms) |
| Approximation, Online, Game Trees & Geometry | 6 | [Approximation, Online, Game Trees & Geometry](#9-approximation-online-game-trees--geometry) |
| **Total** | **50** | **21,788 lines of pure Lean 4** |

---

### 1. Sorting, Searching & Order Statistics

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 01 | **Binary Search Correctness & $O(\log n)$ Query Complexity** *(Mauchly 1946, Knuth 1973)* | Soundness, completeness, and explicit logarithmic query bound `steps ≤ log₂(hi - lo) + 1` on monotone arrays | [Lean 4](theorems/01-binary-search/Theorem.lean) · [Proof](theorems/01-binary-search/proof.md) · [Audit](theorems/01-binary-search/audit.md) · [TeX](theorems/01-binary-search/paper.tex) · [PDF](theorems/01-binary-search/paper.pdf) |
| 02 | **Insertion Sort: Total Correctness, Permutation & Stability** *(Knuth 1973)* | Sorted output, inductive permutation invariance, and key-filter stability preserving equal-key order | [Lean 4](theorems/02-insertion-sort/Theorem.lean) · [Proof](theorems/02-insertion-sort/proof.md) · [Audit](theorems/02-insertion-sort/audit.md) · [TeX](theorems/02-insertion-sort/paper.tex) · [PDF](theorems/02-insertion-sort/paper.pdf) |
| 03 | **Merge Sort: Divide-and-Conquer Correctness & Permutation** *(von Neumann 1945)* | Well-founded top-down `mergeSort`, sortedness, exact multiplicity preservation, and length invariance | [Lean 4](theorems/03-merge-sort/Theorem.lean) · [Proof](theorems/03-merge-sort/proof.md) · [Audit](theorems/03-merge-sort/audit.md) · [TeX](theorems/03-merge-sort/paper.tex) · [PDF](theorems/03-merge-sort/paper.pdf) |
| 04 | **Quicksort: Partition Invariant & Total Correctness** *(Hoare 1961)* | Partition invariants (`≤ pivot`, `> pivot`), well-founded termination, sortedness, and permutation | [Lean 4](theorems/04-quicksort/Theorem.lean) · [Proof](theorems/04-quicksort/proof.md) · [Audit](theorems/04-quicksort/audit.md) · [TeX](theorems/04-quicksort/paper.tex) · [PDF](theorems/04-quicksort/paper.pdf) |
| 05 | **Comparison Sorting $\Omega(n \log n)$ Lower Bound** *(Ford–Johnson 1959, Knuth 1973)* | Decision-tree leaf bound `n! ≤ 2^depth` and Stirling-style bound `(n/2)^(n/2) ≤ 2^depth` via explicit `allPerms` | [Lean 4](theorems/05-comparison-sorting-lower-bound/Theorem.lean) · [Proof](theorems/05-comparison-sorting-lower-bound/proof.md) · [Audit](theorems/05-comparison-sorting-lower-bound/audit.md) · [TeX](theorems/05-comparison-sorting-lower-bound/paper.tex) · [PDF](theorems/05-comparison-sorting-lower-bound/paper.pdf) |
| 06 | **Order Statistics & Quickselect Correctness** *(Hoare 1961)* | 3-way partition Quickselect proven equal to `(sort xs)[k]?` with rank-count characterization | [Lean 4](theorems/06-selection-quickselect/Theorem.lean) · [Proof](theorems/06-selection-quickselect/proof.md) · [Audit](theorems/06-selection-quickselect/audit.md) · [TeX](theorems/06-selection-quickselect/paper.tex) · [PDF](theorems/06-selection-quickselect/paper.pdf) |

### 2. Greedy Algorithms & Matroids

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 07 | **Greedy Interval Scheduling: Earliest Finish Time** *(Kleinberg–Tardos)* | Pairwise compatibility and maximum cardinality via index-by-index stays-ahead exchange induction | [Lean 4](theorems/07-interval-scheduling/Theorem.lean) · [Proof](theorems/07-interval-scheduling/proof.md) · [Audit](theorems/07-interval-scheduling/audit.md) · [TeX](theorems/07-interval-scheduling/paper.tex) · [PDF](theorems/07-interval-scheduling/paper.pdf) |
| 08 | **Huffman Coding & Kraft's Inequality** *(Kraft 1949, Huffman 1952)* | Scaled Kraft inequality & full-tree equality, sibling exchange lemma, and WPL optimality of Huffman's algorithm | [Lean 4](theorems/08-huffman-coding/Theorem.lean) · [Proof](theorems/08-huffman-coding/proof.md) · [Audit](theorems/08-huffman-coding/audit.md) · [TeX](theorems/08-huffman-coding/paper.tex) · [PDF](theorems/08-huffman-coding/paper.pdf) |
| 09 | **Fractional Knapsack: Greedy Ratio-Order Optimality** *(Dantzig 1957)* | Exact non-negative rational (`NNRat`) greedy algorithm proven optimal via LP-duality threshold inequality | [Lean 4](theorems/09-fractional-knapsack/Theorem.lean) · [Proof](theorems/09-fractional-knapsack/proof.md) · [Audit](theorems/09-fractional-knapsack/audit.md) · [TeX](theorems/09-fractional-knapsack/paper.tex) · [PDF](theorems/09-fractional-knapsack/paper.pdf) |
| 10 | **Rado–Edmonds Matroid Greedy Theorem** *(Rado 1957, Edmonds 1971)* | Finite matroid axioms, prefix dominance `|I ∩ P| ≤ |G ∩ P|`, Abel summation, and maximum-weight basis optimality | [Lean 4](theorems/10-matroid-greedy-theorem/Theorem.lean) · [Proof](theorems/10-matroid-greedy-theorem/proof.md) · [Audit](theorems/10-matroid-greedy-theorem/audit.md) · [TeX](theorems/10-matroid-greedy-theorem/paper.tex) · [PDF](theorems/10-matroid-greedy-theorem/paper.pdf) |

### 3. Dynamic Programming & Sequence Optimization

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 11 | **Longest Common Subsequence (LCS)** *(Wagner–Fischer 1974, Hirschberg 1975)* | Optimal substructure, witness subsequence soundness (`lcsSeq`), and exact length optimality over all common subsequences | [Lean 4](theorems/11-longest-common-subsequence/Theorem.lean) · [Proof](theorems/11-longest-common-subsequence/proof.md) · [Audit](theorems/11-longest-common-subsequence/audit.md) · [TeX](theorems/11-longest-common-subsequence/paper.tex) · [PDF](theorems/11-longest-common-subsequence/paper.pdf) |
| 12 | **0/1 Knapsack Dynamic Programming** *(Bellman 1957)* | Bellman recurrence, feasible witness extraction, and exact optimality over all weight-feasible sublists | [Lean 4](theorems/12-knapsack-01-dp/Theorem.lean) · [Proof](theorems/12-knapsack-01-dp/proof.md) · [Audit](theorems/12-knapsack-01-dp/audit.md) · [TeX](theorems/12-knapsack-01-dp/paper.tex) · [PDF](theorems/12-knapsack-01-dp/paper.pdf) |
| 13 | **Levenshtein Edit Distance & Metric Axioms** *(Levenshtein 1965, Wagner–Fischer 1974)* | Typed edit scripts, DP exactness, identity of indiscernibles, symmetry, and triangle inequality | [Lean 4](theorems/13-edit-distance-levenshtein/Theorem.lean) · [Proof](theorems/13-edit-distance-levenshtein/proof.md) · [Audit](theorems/13-edit-distance-levenshtein/audit.md) · [TeX](theorems/13-edit-distance-levenshtein/paper.tex) · [PDF](theorems/13-edit-distance-levenshtein/paper.pdf) |
| 14 | **Kadane's Maximum Subarray Algorithm** *(Bentley 1984)* | Single-pass prefix invariant proving both attainability by a contiguous subarray and global upper bound | [Lean 4](theorems/14-kadane-maximum-subarray/Theorem.lean) · [Proof](theorems/14-kadane-maximum-subarray/proof.md) · [Audit](theorems/14-kadane-maximum-subarray/audit.md) · [TeX](theorems/14-kadane-maximum-subarray/paper.tex) · [PDF](theorems/14-kadane-maximum-subarray/paper.pdf) |
| 41 | **Longest Increasing Subsequence, Patience Sorting & Erdős–Szekeres** *(Erdős–Szekeres 1935, Schensted 1961)* | Weak pile duality, exact patience-sorting back-pointer LIS optimality, and Erdős–Szekeres theorem | [Lean 4](theorems/41-longest-increasing-subsequence/Theorem.lean) · [Proof](theorems/41-longest-increasing-subsequence/proof.md) · [Audit](theorems/41-longest-increasing-subsequence/audit.md) · [TeX](theorems/41-longest-increasing-subsequence/paper.tex) · [PDF](theorems/41-longest-increasing-subsequence/paper.pdf) |
| 42 | **Matrix Chain Multiplication DP** *(Godbole 1973, CLRS)* | Interval DP recurrence, parenthesization tree witness (`mcmTree`), and global cost optimality | [Lean 4](theorems/42-matrix-chain-multiplication/Theorem.lean) · [Proof](theorems/42-matrix-chain-multiplication/proof.md) · [Audit](theorems/42-matrix-chain-multiplication/audit.md) · [TeX](theorems/42-matrix-chain-multiplication/paper.tex) · [PDF](theorems/42-matrix-chain-multiplication/paper.pdf) |
| 43 | **Minimum Coin Change DP** *(Wright 1975, CLRS)* | Exact DP soundness, witness combination extraction, minimum-length optimality, and infeasibility iff | [Lean 4](theorems/43-coin-change-dp/Theorem.lean) · [Proof](theorems/43-coin-change-dp/proof.md) · [Audit](theorems/43-coin-change-dp/audit.md) · [TeX](theorems/43-coin-change-dp/paper.tex) · [PDF](theorems/43-coin-change-dp/paper.pdf) |

### 4. Graph Algorithms, Shortest Paths & Spanning Trees

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 15 | **Breadth-First Search: Unweighted Shortest Paths** *(Moore 1959, Lee 1961)* | Layered BFS expansion proven exact (`bfsDist s v = some d ↔ IsShortestDist s v d`) and complete for unreachability | [Lean 4](theorems/15-bfs-shortest-paths/Theorem.lean) · [Proof](theorems/15-bfs-shortest-paths/proof.md) · [Audit](theorems/15-bfs-shortest-paths/audit.md) · [TeX](theorems/15-bfs-shortest-paths/paper.tex) · [PDF](theorems/15-bfs-shortest-paths/paper.pdf) |
| 16 | **Topological Sorting & DAG Characterization** *(Kahn 1962)* | Full iff `IsDAG G ↔ ∃ topoOrder` via constructive Kahn source-peeling and bijective position assignment | [Lean 4](theorems/16-topological-sort-dag/Theorem.lean) · [Proof](theorems/16-topological-sort-dag/proof.md) · [Audit](theorems/16-topological-sort-dag/audit.md) · [TeX](theorems/16-topological-sort-dag/paper.tex) · [PDF](theorems/16-topological-sort-dag/paper.pdf) |
| 17 | **Dijkstra's Shortest-Path Algorithm** *(Dijkstra 1959)* | Settled-set invariant preservation and total shortest-path optimality after `n` iterations on non-negative weights | [Lean 4](theorems/17-dijkstra-shortest-paths/Theorem.lean) · [Proof](theorems/17-dijkstra-shortest-paths/proof.md) · [Audit](theorems/17-dijkstra-shortest-paths/audit.md) · [TeX](theorems/17-dijkstra-shortest-paths/paper.tex) · [PDF](theorems/17-dijkstra-shortest-paths/paper.pdf) |
| 18 | **Bellman–Ford & Negative-Cycle Detection** *(Ford 1956, Bellman 1958)* | Exact `k`-edge relaxation optimality, Pigeonhole cycle extraction, global optimality, and round-`n` negative-cycle detection | [Lean 4](theorems/18-bellman-ford-shortest-paths/Theorem.lean) · [Proof](theorems/18-bellman-ford-shortest-paths/proof.md) · [Audit](theorems/18-bellman-ford-shortest-paths/audit.md) · [TeX](theorems/18-bellman-ford-shortest-paths/paper.tex) · [PDF](theorems/18-bellman-ford-shortest-paths/paper.pdf) |
| 19 | **Minimum Spanning Trees: Cut & Cycle Properties** *(Borůvka 1926, Kruskal 1956, Prim 1957)* | Tree exchange lemma, Cut Property (existence & uniqueness), Cycle Property, and unified Kruskal/Prim safe-edge soundness | [Lean 4](theorems/19-mst-cut-cycle-properties/Theorem.lean) · [Proof](theorems/19-mst-cut-cycle-properties/proof.md) · [Audit](theorems/19-mst-cut-cycle-properties/audit.md) · [TeX](theorems/19-mst-cut-cycle-properties/paper.tex) · [PDF](theorems/19-mst-cut-cycle-properties/paper.pdf) |
| 26 | **Floyd–Warshall All-Pairs Shortest Paths** *(Roy 1959, Floyd 1962, Warshall 1962)* | `k`-intermediate-vertex DP invariant proving exact all-pairs shortest-path weights after `n` stages | [Lean 4](theorems/26-floyd-warshall-apsp/Theorem.lean) · [Proof](theorems/26-floyd-warshall-apsp/proof.md) · [Audit](theorems/26-floyd-warshall-apsp/audit.md) · [TeX](theorems/26-floyd-warshall-apsp/paper.tex) · [PDF](theorems/26-floyd-warshall-apsp/paper.pdf) |
| 27 | **Strongly Connected Components & DAG Condensation** *(Tarjan 1972, Kosaraju 1978, Sharir 1981)* | SCC equivalence relation, transpose-graph SCC invariance, and acyclicity of the condensation DAG | [Lean 4](theorems/27-kosaraju-scc-condensation/Theorem.lean) · [Proof](theorems/27-kosaraju-scc-condensation/proof.md) · [Audit](theorems/27-kosaraju-scc-condensation/audit.md) · [TeX](theorems/27-kosaraju-scc-condensation/paper.tex) · [PDF](theorems/27-kosaraju-scc-condensation/paper.pdf) |
| 28 | **Bipartite Graph Characterization (2-Colorability $\iff$ No Odd Cycle)** *(König 1936)* | Full iff characterization via BFS distance-parity 2-coloring and odd closed-walk obstruction | [Lean 4](theorems/28-bipartite-odd-cycle-bfs/Theorem.lean) · [Proof](theorems/28-bipartite-odd-cycle-bfs/proof.md) · [Audit](theorems/28-bipartite-odd-cycle-bfs/audit.md) · [TeX](theorems/28-bipartite-odd-cycle-bfs/paper.tex) · [PDF](theorems/28-bipartite-odd-cycle-bfs/paper.pdf) |
| 29 | **Eulerian Circuit Theorem (Euler–Hierholzer)** *(Euler 1736, Hierholzer 1873)* | Necessity of even degrees, closed-trail extraction & Hierholzer cycle splicing, and full connected-graph sufficiency | [Lean 4](theorems/29-eulerian-circuit-hierholzer/Theorem.lean) · [Proof](theorems/29-eulerian-circuit-hierholzer/proof.md) · [Audit](theorems/29-eulerian-circuit-hierholzer/audit.md) · [TeX](theorems/29-eulerian-circuit-hierholzer/paper.tex) · [PDF](theorems/29-eulerian-circuit-hierholzer/paper.pdf) |

### 5. Network Flows & Matching Theory

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 20 | **Max-Flow Min-Cut Theorem & Ford–Fulkerson** *(Ford–Fulkerson 1956, Elias–Feinstein–Shannon 1956)* | Weak duality, residual augmenting-path lemma, zero-augmenting-path strong duality, and integral max-flow existence | [Lean 4](theorems/20-max-flow-min-cut/Theorem.lean) · [Proof](theorems/20-max-flow-min-cut/proof.md) · [Audit](theorems/20-max-flow-min-cut/audit.md) · [TeX](theorems/20-max-flow-min-cut/paper.tex) · [PDF](theorems/20-max-flow-min-cut/paper.pdf) |
| 21 | **Gale–Shapley Stable Matching** *(Gale–Shapley 1962)* | Termination in `≤ n²` proposals, bijection/perfection, stability (no blocking pairs), and proposer-optimality | [Lean 4](theorems/21-gale-shapley-stable-matching/Theorem.lean) · [Proof](theorems/21-gale-shapley-stable-matching/proof.md) · [Audit](theorems/21-gale-shapley-stable-matching/audit.md) · [TeX](theorems/21-gale-shapley-stable-matching/paper.tex) · [PDF](theorems/21-gale-shapley-stable-matching/paper.pdf) |
| 30 | **Hall's Marriage Theorem & König's Minimax Theorem** *(König 1931, Hall 1935)* | Bipartite weak duality, Hall's `|S| ≤ |N(S)|` iff characterization, and König's `maxMatching = minVertexCover` | [Lean 4](theorems/30-konig-hall-bipartite-matching/Theorem.lean) · [Proof](theorems/30-konig-hall-bipartite-matching/proof.md) · [Audit](theorems/30-konig-hall-bipartite-matching/audit.md) · [TeX](theorems/30-konig-hall-bipartite-matching/paper.tex) · [PDF](theorems/30-konig-hall-bipartite-matching/paper.pdf) |

### 6. Data Structures & Amortized Analysis

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 23 | **Binary Search Trees: Search, Insertion & Deletion** *(Windley 1960, Booth–Colin 1960)* | Strict BST ordering invariant preserved by `insert`/`delete`, exact `search` iff `mem`, and strictly sorted `inorder` | [Lean 4](theorems/23-binary-search-tree/Theorem.lean) · [Proof](theorems/23-binary-search-tree/proof.md) · [Audit](theorems/23-binary-search-tree/audit.md) · [TeX](theorems/23-binary-search-tree/paper.tex) · [PDF](theorems/23-binary-search-tree/paper.pdf) |
| 31 | **Binary Min-Heap & Heapsort Correctness** *(Williams 1964, Floyd 1964)* | Heap invariant & count preservation for `merge`/`insert`/`deleteMin`, global `findMin`, and `heapSort` correctness | [Lean 4](theorems/31-binary-heap-heapsort/Theorem.lean) · [Proof](theorems/31-binary-heap-heapsort/proof.md) · [Audit](theorems/31-binary-heap-heapsort/audit.md) · [TeX](theorems/31-binary-heap-heapsort/paper.tex) · [PDF](theorems/31-binary-heap-heapsort/paper.pdf) |
| 32 | **AVL Trees: Rotations, Balance & $O(\log n)$ Height** *(Adelson-Velsky & Landis 1962)* | Single/double rotations preserving `IsBST`, `insert` preserving `IsAVL`, and Fibonacci size lower bound `≥ F_{h+2} - 1` | [Lean 4](theorems/32-avl-tree-balance/Theorem.lean) · [Proof](theorems/32-avl-tree-balance/proof.md) · [Audit](theorems/32-avl-tree-balance/audit.md) · [TeX](theorems/32-avl-tree-balance/paper.tex) · [PDF](theorems/32-avl-tree-balance/paper.pdf) |
| 33 | **Disjoint-Set Union (Union-Find) & Union-by-Rank** *(Galler–Fischer 1964, Tarjan 1975)* | Acyclic parent-forest & rank-monotonicity invariants, exact equivalence-class merge, and `2^rank ≤ n` height bound | [Lean 4](theorems/33-union-find-disjoint-sets/Theorem.lean) · [Proof](theorems/33-union-find-disjoint-sets/proof.md) · [Audit](theorems/33-union-find-disjoint-sets/audit.md) · [TeX](theorems/33-union-find-disjoint-sets/paper.tex) · [PDF](theorems/33-union-find-disjoint-sets/paper.pdf) |
| 34 | **Segment Tree: Range-Sum Query & Point Update** *(Bentley 1977)* | Node-sum invariant for `build`/`update`, exact range-sum `query l r`, and logarithmic height bound | [Lean 4](theorems/34-segment-tree-range-query/Theorem.lean) · [Proof](theorems/34-segment-tree-range-query/proof.md) · [Audit](theorems/34-segment-tree-range-query/audit.md) · [TeX](theorems/34-segment-tree-range-query/paper.tex) · [PDF](theorems/34-segment-tree-range-query/paper.pdf) |
| 35 | **Amortized Analysis: Potential Method, Binary Counter & Two-Stack Queue** *(Tarjan 1985)* | Telescoping potential identity, `2k` bit-flip bound for binary counter, and FIFO + `2k` stack-op bound for two-stack queue | [Lean 4](theorems/35-amortized-potential-method/Theorem.lean) · [Proof](theorems/35-amortized-potential-method/proof.md) · [Audit](theorems/35-amortized-potential-method/audit.md) · [TeX](theorems/35-amortized-potential-method/paper.tex) · [PDF](theorems/35-amortized-potential-method/paper.pdf) |

### 7. Divide & Conquer and Number-Theoretic Algorithms

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 24 | **Euclidean & Extended Euclidean Algorithm + Lamé's Bound** *(Euclid ~300 BCE, Lamé 1844)* | Universal GCD property, Bézout's identity `ax + by = gcd(a, b)`, Lamé's Fibonacci bound, and $O(\log b)$ steps | [Lean 4](theorems/24-euclid-gcd-extended/Theorem.lean) · [Proof](theorems/24-euclid-gcd-extended/proof.md) · [Audit](theorems/24-euclid-gcd-extended/audit.md) · [TeX](theorems/24-euclid-gcd-extended/paper.tex) · [PDF](theorems/24-euclid-gcd-extended/paper.pdf) |
| 36 | **Master Theorem for Divide-and-Conquer Recurrences** *(Bentley–Haken–Saxe 1980, CLRS)* | Exact recursion-tree expansion and all three Master Theorem cases (leaf-dominated, balanced, root-dominated) | [Lean 4](theorems/36-master-theorem-recurrences/Theorem.lean) · [Proof](theorems/36-master-theorem-recurrences/proof.md) · [Audit](theorems/36-master-theorem-recurrences/audit.md) · [TeX](theorems/36-master-theorem-recurrences/paper.tex) · [PDF](theorems/36-master-theorem-recurrences/paper.pdf) |
| 37 | **Karatsuba Fast Multiplication** *(Karatsuba 1960)* | 3-multiplication algebraic identity, exact recursive arithmetic correctness, and strictly sub-quadratic `3^k < 4^k` count | [Lean 4](theorems/37-karatsuba-multiplication/Theorem.lean) · [Proof](theorems/37-karatsuba-multiplication/proof.md) · [Audit](theorems/37-karatsuba-multiplication/audit.md) · [TeX](theorems/37-karatsuba-multiplication/paper.tex) · [PDF](theorems/37-karatsuba-multiplication/paper.pdf) |
| 38 | **Exponentiation by Squaring** *(Pingala ~200 BCE, Knuth)* | Recursive, iterative, and modular `modPow` correctness with explicit `≤ 2 · bitLength n` multiplication bound | [Lean 4](theorems/38-binary-exponentiation/Theorem.lean) · [Proof](theorems/38-binary-exponentiation/proof.md) · [Audit](theorems/38-binary-exponentiation/audit.md) · [TeX](theorems/38-binary-exponentiation/paper.tex) · [PDF](theorems/38-binary-exponentiation/paper.pdf) |
| 39 | **Chinese Remainder Theorem & Constructive Reconstruction** *(Sunzi ~3rd c. CE, Gauss 1801)* | Constructive Bézout solver for coprime pairs and pairwise-coprime lists with exact existence and uniqueness mod `∏ m_i` | [Lean 4](theorems/39-chinese-remainder-theorem/Theorem.lean) · [Proof](theorems/39-chinese-remainder-theorem/proof.md) · [Audit](theorems/39-chinese-remainder-theorem/audit.md) · [TeX](theorems/39-chinese-remainder-theorem/paper.tex) · [PDF](theorems/39-chinese-remainder-theorem/paper.pdf) |
| 40 | **Sieve of Eratosthenes & Trial-Division Primality** *(Eratosthenes ~240 BCE)* | Square-root prime divisor lemma, exact trial-division decidability, and full soundness/completeness/sortedness of `sieve n` | [Lean 4](theorems/40-sieve-of-eratosthenes/Theorem.lean) · [Proof](theorems/40-sieve-of-eratosthenes/proof.md) · [Audit](theorems/40-sieve-of-eratosthenes/audit.md) · [TeX](theorems/40-sieve-of-eratosthenes/paper.tex) · [PDF](theorems/40-sieve-of-eratosthenes/paper.pdf) |

### 8. String & Streaming Algorithms

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 22 | **Knuth–Morris–Pratt (KMP) Prefix Function** *(Knuth–Morris–Pratt 1977)* | Exact longest proper border `kmpPi_spec`, complete border-chain enumeration, and mismatch shift soundness | [Lean 4](theorems/22-kmp-prefix-function/Theorem.lean) · [Proof](theorems/22-kmp-prefix-function/proof.md) · [Audit](theorems/22-kmp-prefix-function/audit.md) · [TeX](theorems/22-kmp-prefix-function/paper.tex) · [PDF](theorems/22-kmp-prefix-function/paper.pdf) |
| 44 | **Rabin–Karp String Matching & Rolling Hash** *(Karp–Rabin 1987)* | Exact polynomial rolling-hash algebraic invariant, zero false negatives, and exact match soundness & completeness | [Lean 4](theorems/44-rabin-karp-rolling-hash/Theorem.lean) · [Proof](theorems/44-rabin-karp-rolling-hash/proof.md) · [Audit](theorems/44-rabin-karp-rolling-hash/audit.md) · [TeX](theorems/44-rabin-karp-rolling-hash/paper.tex) · [PDF](theorems/44-rabin-karp-rolling-hash/paper.pdf) |
| 45 | **Boyer–Moore Majority Vote Algorithm** *(Boyer–Moore 1981)* | $O(1)$-space pairing/cancellation invariant proving candidate necessity and full two-pass majority iff | [Lean 4](theorems/45-boyer-moore-majority-vote/Theorem.lean) · [Proof](theorems/45-boyer-moore-majority-vote/proof.md) · [Audit](theorems/45-boyer-moore-majority-vote/audit.md) · [TeX](theorems/45-boyer-moore-majority-vote/paper.tex) · [PDF](theorems/45-boyer-moore-majority-vote/paper.pdf) |

### 9. Approximation, Online, Game Trees & Geometry

| # | Algorithm / Theorem | Key Verified Results | Artifacts |
| :-: | :--- | :--- | :--- |
| 25 | **2-Approximation for Minimum Vertex Cover** *(Gavril 1974, Yannakakis)* | Matching lower bound `|M| ≤ |C|`, maximal-matching endpoint feasibility, and exact `|V(M)| ≤ 2 · OPT` guarantee | [Lean 4](theorems/25-vertex-cover-2-approx/Theorem.lean) · [Proof](theorems/25-vertex-cover-2-approx/proof.md) · [Audit](theorems/25-vertex-cover-2-approx/audit.md) · [TeX](theorems/25-vertex-cover-2-approx/paper.tex) · [PDF](theorems/25-vertex-cover-2-approx/paper.pdf) |
| 46 | **Greedy Set Cover: $H_n$-Approximation Guarantee** *(Johnson 1974, Lovász 1975, Chvátal 1979)* | Constructive feasibility, greedy averaging & harmonic charging bound proving `|Greedy| ≤ H_n · |OPT|` in exact `NNRat` | [Lean 4](theorems/46-greedy-set-cover-approx/Theorem.lean) · [Proof](theorems/46-greedy-set-cover-approx/proof.md) · [Audit](theorems/46-greedy-set-cover-approx/audit.md) · [TeX](theorems/46-greedy-set-cover-approx/paper.tex) · [PDF](theorems/46-greedy-set-cover-approx/paper.pdf) |
| 47 | **Graham's List Scheduling: $(2 - 1/m)$-Approximation** *(Graham 1966)* | Job & average-load lower bounds and exact integer makespan bound `m · C_max(Greedy) ≤ (2m - 1) · OPT` | [Lean 4](theorems/47-graham-list-scheduling/Theorem.lean) · [Proof](theorems/47-graham-list-scheduling/proof.md) · [Audit](theorems/47-graham-list-scheduling/audit.md) · [TeX](theorems/47-graham-list-scheduling/paper.tex) · [PDF](theorems/47-graham-list-scheduling/paper.pdf) |
| 48 | **Online Algorithms: Ski Rental $(2 - 1/B)$-Competitive Bound** *(Karlin–Manasse–Rudolph–Sleator 1988)* | Exact deterministic upper bound for buying on day `B` and matching adversarial lower bound for every deterministic threshold | [Lean 4](theorems/48-ski-rental-online-2-approx/Theorem.lean) · [Proof](theorems/48-ski-rental-online-2-approx/proof.md) · [Audit](theorems/48-ski-rental-online-2-approx/audit.md) · [TeX](theorems/48-ski-rental-online-2-approx/paper.tex) · [PDF](theorems/48-ski-rental-online-2-approx/paper.pdf) |
| 49 | **Minimax Game Trees & Alpha-Beta Pruning Equivalence** *(Knuth–Moore 1975)* | Full Knuth–Moore fail-low / exact / fail-high specification theorem and exact root equivalence `alphaBeta = minimax` | [Lean 4](theorems/49-minimax-alpha-beta-pruning/Theorem.lean) · [Proof](theorems/49-minimax-alpha-beta-pruning/proof.md) · [Audit](theorems/49-minimax-alpha-beta-pruning/audit.md) · [TeX](theorems/49-minimax-alpha-beta-pruning/paper.tex) · [PDF](theorems/49-minimax-alpha-beta-pruning/paper.pdf) |
| 50 | **2D Convex Hull: Andrew's Monotone Chain** *(Graham 1972, Andrew 1979)* | Exact integer cross-product orientation laws, strict left-turn convexity invariant, and full lower-hull envelope containment | [Lean 4](theorems/50-convex-hull-monotone-chain/Theorem.lean) · [Proof](theorems/50-convex-hull-monotone-chain/proof.md) · [Audit](theorems/50-convex-hull-monotone-chain/audit.md) · [TeX](theorems/50-convex-hull-monotone-chain/paper.tex) · [PDF](theorems/50-convex-hull-monotone-chain/paper.pdf) |

---

## Repository Structure

```text
algorithms-lean/
├── .github/workflows/verify.yml   # GitHub Actions CI: Lean 4 typecheck, axiom audit & doc check
├── lean-toolchain                 # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── LICENSE                        # MIT License
├── README.md
└── theorems/
    └── NN-algorithm-name/
        ├── Theorem.lean           # Zero-dependency Lean 4 formalization + #print axioms
        ├── proof.md               # Historical context, proof walkthrough & Lean mapping
        ├── audit.md               # Kernel axiom audit & integrity checklist
        ├── paper.tex              # LaTeX source for standalone paper
        └── paper.pdf              # Compiled PDF paper
```

## Local Verification

With Lean 4 (`elan`) installed, verify all theorem modules and inspect their axioms from the repository root:

```bash
for f in theorems/*/Theorem.lean; do
  echo "=== Verifying $f ==="
  lean "$f"
done
```

GitHub Actions automatically runs the exact same typecheck, rejects any `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` usage, and verifies that every theorem directory contains `Theorem.lean`, `proof.md`, `audit.md`, `paper.tex`, and `paper.pdf`.

## Author & License

Maintained by **Rajath Gadagkar**. Released under the [MIT License](LICENSE).
