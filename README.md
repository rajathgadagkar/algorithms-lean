# algorithms-lean

[![Verify Lean 4 Algorithm Proofs](https://github.com/rajathgadagkar/algorithms-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/rajathgadagkar/algorithms-lean/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Machine-checked proofs of classic algorithms and data structures in pure Lean 4** — zero `sorry`, zero external dependencies (no Mathlib), zero `native_decide`, and zero custom axioms.

Companion repository to [`complexity-theory-lean`](https://github.com/rajathgadagkar/complexity-theory-lean). Every theorem directory contains:
- **`Theorem.lean`** — self-contained Lean 4 formalization with `#print axioms` audit
- **`proof.md`** — historical context, theorem statement, proof walkthrough, and Lean mapping
- **`audit.md`** — exact kernel axiom audit and integrity checklist
- **`paper.tex`** & **`paper.pdf`** — standalone LaTeX paper and compiled PDF

---

## Theorem Index (25 Verified Algorithms)

| # | Algorithm / Theorem | Lean 4 | Walkthrough | Audit | Paper |
|---:|---|---|---|---|---|
| 01 | **Binary Search Correctness & $O(\log n)$ Query Complexity** (Mauchly 1946, Knuth 1973) | [`Theorem.lean`](theorems/01-binary-search/Theorem.lean) | [`proof.md`](theorems/01-binary-search/proof.md) | [`audit.md`](theorems/01-binary-search/audit.md) | [`paper.tex`](theorems/01-binary-search/paper.tex) · [`paper.pdf`](theorems/01-binary-search/paper.pdf) |
| 02 | **Insertion Sort: Total Correctness, Permutation & Stability** (Knuth 1973) | [`Theorem.lean`](theorems/02-insertion-sort/Theorem.lean) | [`proof.md`](theorems/02-insertion-sort/proof.md) | [`audit.md`](theorems/02-insertion-sort/audit.md) | [`paper.tex`](theorems/02-insertion-sort/paper.tex) · [`paper.pdf`](theorems/02-insertion-sort/paper.pdf) |
| 03 | **Merge Sort: Divide-and-Conquer Correctness & Permutation** (von Neumann 1945) | [`Theorem.lean`](theorems/03-merge-sort/Theorem.lean) | [`proof.md`](theorems/03-merge-sort/proof.md) | [`audit.md`](theorems/03-merge-sort/audit.md) | [`paper.tex`](theorems/03-merge-sort/paper.tex) · [`paper.pdf`](theorems/03-merge-sort/paper.pdf) |
| 04 | **Quicksort: Partition Invariant & Total Correctness** (Hoare 1961) | [`Theorem.lean`](theorems/04-quicksort/Theorem.lean) | [`proof.md`](theorems/04-quicksort/proof.md) | [`audit.md`](theorems/04-quicksort/audit.md) | [`paper.tex`](theorems/04-quicksort/paper.tex) · [`paper.pdf`](theorems/04-quicksort/paper.pdf) |
| 05 | **Comparison Sorting $\Omega(n \log n)$ Information-Theoretic Lower Bound** (Ford–Johnson 1959, Knuth 1973) | [`Theorem.lean`](theorems/05-comparison-sorting-lower-bound/Theorem.lean) | [`proof.md`](theorems/05-comparison-sorting-lower-bound/proof.md) | [`audit.md`](theorems/05-comparison-sorting-lower-bound/audit.md) | [`paper.tex`](theorems/05-comparison-sorting-lower-bound/paper.tex) · [`paper.pdf`](theorems/05-comparison-sorting-lower-bound/paper.pdf) |
| 06 | **Order Statistics & Quickselect Correctness** (Hoare 1961) | [`Theorem.lean`](theorems/06-selection-quickselect/Theorem.lean) | [`proof.md`](theorems/06-selection-quickselect/proof.md) | [`audit.md`](theorems/06-selection-quickselect/audit.md) | [`paper.tex`](theorems/06-selection-quickselect/paper.tex) · [`paper.pdf`](theorems/06-selection-quickselect/paper.pdf) |
| 07 | **Greedy Interval Scheduling: Earliest Finish Time Optimality** (Kleinberg–Tardos) | [`Theorem.lean`](theorems/07-interval-scheduling/Theorem.lean) | [`proof.md`](theorems/07-interval-scheduling/proof.md) | [`audit.md`](theorems/07-interval-scheduling/audit.md) | [`paper.tex`](theorems/07-interval-scheduling/paper.tex) · [`paper.pdf`](theorems/07-interval-scheduling/paper.pdf) |
| 08 | **Huffman Coding: Prefix-Free Optimality & Kraft's Inequality** (Kraft 1949, Huffman 1952) | [`Theorem.lean`](theorems/08-huffman-coding/Theorem.lean) | [`proof.md`](theorems/08-huffman-coding/proof.md) | [`audit.md`](theorems/08-huffman-coding/audit.md) | [`paper.tex`](theorems/08-huffman-coding/paper.tex) · [`paper.pdf`](theorems/08-huffman-coding/paper.pdf) |
| 09 | **Fractional Knapsack: Greedy Ratio-Order Optimality** (Dantzig 1957) | [`Theorem.lean`](theorems/09-fractional-knapsack/Theorem.lean) | [`proof.md`](theorems/09-fractional-knapsack/proof.md) | [`audit.md`](theorems/09-fractional-knapsack/audit.md) | [`paper.tex`](theorems/09-fractional-knapsack/paper.tex) · [`paper.pdf`](theorems/09-fractional-knapsack/paper.pdf) |
| 10 | **Rado–Edmonds Matroid Greedy Theorem** (Rado 1957, Edmonds 1971) | [`Theorem.lean`](theorems/10-matroid-greedy-theorem/Theorem.lean) | [`proof.md`](theorems/10-matroid-greedy-theorem/proof.md) | [`audit.md`](theorems/10-matroid-greedy-theorem/audit.md) | [`paper.tex`](theorems/10-matroid-greedy-theorem/paper.tex) · [`paper.pdf`](theorems/10-matroid-greedy-theorem/paper.pdf) |
| 11 | **Longest Common Subsequence (LCS): Optimal Substructure & DP Correctness** (Wagner–Fischer 1974, Hirschberg 1975) | [`Theorem.lean`](theorems/11-longest-common-subsequence/Theorem.lean) | [`proof.md`](theorems/11-longest-common-subsequence/proof.md) | [`audit.md`](theorems/11-longest-common-subsequence/audit.md) | [`paper.tex`](theorems/11-longest-common-subsequence/paper.tex) · [`paper.pdf`](theorems/11-longest-common-subsequence/paper.pdf) |
| 12 | **0/1 Knapsack Dynamic Programming: Exact Optimality** (Bellman 1957) | [`Theorem.lean`](theorems/12-knapsack-01-dp/Theorem.lean) | [`proof.md`](theorems/12-knapsack-01-dp/proof.md) | [`audit.md`](theorems/12-knapsack-01-dp/audit.md) | [`paper.tex`](theorems/12-knapsack-01-dp/paper.tex) · [`paper.pdf`](theorems/12-knapsack-01-dp/paper.pdf) |
| 13 | **Levenshtein Edit Distance: Metric Properties & DP Correctness** (Levenshtein 1965, Wagner–Fischer 1974) | [`Theorem.lean`](theorems/13-edit-distance-levenshtein/Theorem.lean) | [`proof.md`](theorems/13-edit-distance-levenshtein/proof.md) | [`audit.md`](theorems/13-edit-distance-levenshtein/audit.md) | [`paper.tex`](theorems/13-edit-distance-levenshtein/paper.tex) · [`paper.pdf`](theorems/13-edit-distance-levenshtein/paper.pdf) |
| 14 | **Kadane's Maximum Subarray Algorithm: Linear-Time Optimality** (Bentley 1984) | [`Theorem.lean`](theorems/14-kadane-maximum-subarray/Theorem.lean) | [`proof.md`](theorems/14-kadane-maximum-subarray/proof.md) | [`audit.md`](theorems/14-kadane-maximum-subarray/audit.md) | [`paper.tex`](theorems/14-kadane-maximum-subarray/paper.tex) · [`paper.pdf`](theorems/14-kadane-maximum-subarray/paper.pdf) |
| 15 | **Breadth-First Search: Unweighted Shortest-Path Optimality** (Moore 1959, Lee 1961) | [`Theorem.lean`](theorems/15-bfs-shortest-paths/Theorem.lean) | [`proof.md`](theorems/15-bfs-shortest-paths/proof.md) | [`audit.md`](theorems/15-bfs-shortest-paths/audit.md) | [`paper.tex`](theorems/15-bfs-shortest-paths/paper.tex) · [`paper.pdf`](theorems/15-bfs-shortest-paths/paper.pdf) |
| 16 | **Topological Sorting & Acyclicity Characterization of DAGs** (Kahn 1962) | [`Theorem.lean`](theorems/16-topological-sort-dag/Theorem.lean) | [`proof.md`](theorems/16-topological-sort-dag/proof.md) | [`audit.md`](theorems/16-topological-sort-dag/audit.md) | [`paper.tex`](theorems/16-topological-sort-dag/paper.tex) · [`paper.pdf`](theorems/16-topological-sort-dag/paper.pdf) |
| 17 | **Dijkstra's Algorithm: Non-Negative Shortest-Path Optimality** (Dijkstra 1959) | [`Theorem.lean`](theorems/17-dijkstra-shortest-paths/Theorem.lean) | [`proof.md`](theorems/17-dijkstra-shortest-paths/proof.md) | [`audit.md`](theorems/17-dijkstra-shortest-paths/audit.md) | [`paper.tex`](theorems/17-dijkstra-shortest-paths/paper.tex) · [`paper.pdf`](theorems/17-dijkstra-shortest-paths/paper.pdf) |
| 18 | **Bellman–Ford Algorithm: Shortest Paths & Negative-Cycle Detection** (Ford 1956, Bellman 1958) | [`Theorem.lean`](theorems/18-bellman-ford-shortest-paths/Theorem.lean) | [`proof.md`](theorems/18-bellman-ford-shortest-paths/proof.md) | [`audit.md`](theorems/18-bellman-ford-shortest-paths/audit.md) | [`paper.tex`](theorems/18-bellman-ford-shortest-paths/paper.tex) · [`paper.pdf`](theorems/18-bellman-ford-shortest-paths/paper.pdf) |
| 19 | **Minimum Spanning Trees: Cut Property, Cycle Property & Kruskal/Prim Optimality** (Borůvka 1926, Kruskal 1956, Prim 1957) | [`Theorem.lean`](theorems/19-mst-cut-cycle-properties/Theorem.lean) | [`proof.md`](theorems/19-mst-cut-cycle-properties/proof.md) | [`audit.md`](theorems/19-mst-cut-cycle-properties/audit.md) | [`paper.tex`](theorems/19-mst-cut-cycle-properties/paper.tex) · [`paper.pdf`](theorems/19-mst-cut-cycle-properties/paper.pdf) |
| 20 | **Max-Flow Min-Cut Theorem & Ford–Fulkerson Augmenting Paths** (Ford–Fulkerson 1956, Elias–Feinstein–Shannon 1956) | [`Theorem.lean`](theorems/20-max-flow-min-cut/Theorem.lean) | [`proof.md`](theorems/20-max-flow-min-cut/proof.md) | [`audit.md`](theorems/20-max-flow-min-cut/audit.md) | [`paper.tex`](theorems/20-max-flow-min-cut/paper.tex) · [`paper.pdf`](theorems/20-max-flow-min-cut/paper.pdf) |
| 21 | **Gale–Shapley Stable Matching: Termination, Stability & Proposer-Optimality** (Gale–Shapley 1962) | [`Theorem.lean`](theorems/21-gale-shapley-stable-matching/Theorem.lean) | [`proof.md`](theorems/21-gale-shapley-stable-matching/proof.md) | [`audit.md`](theorems/21-gale-shapley-stable-matching/audit.md) | [`paper.tex`](theorems/21-gale-shapley-stable-matching/paper.tex) · [`paper.pdf`](theorems/21-gale-shapley-stable-matching/paper.pdf) |
| 22 | **Knuth–Morris–Pratt (KMP) Prefix Function & Failure-Link Soundness** (Knuth–Morris–Pratt 1977) | [`Theorem.lean`](theorems/22-kmp-prefix-function/Theorem.lean) | [`proof.md`](theorems/22-kmp-prefix-function/proof.md) | [`audit.md`](theorems/22-kmp-prefix-function/audit.md) | [`paper.tex`](theorems/22-kmp-prefix-function/paper.tex) · [`paper.pdf`](theorems/22-kmp-prefix-function/paper.pdf) |
| 23 | **Binary Search Trees: Ordering Invariant, Search, Insertion & Deletion Correctness** (Windley 1960, Booth–Colin 1960) | [`Theorem.lean`](theorems/23-binary-search-tree/Theorem.lean) | [`proof.md`](theorems/23-binary-search-tree/proof.md) | [`audit.md`](theorems/23-binary-search-tree/audit.md) | [`paper.tex`](theorems/23-binary-search-tree/paper.tex) · [`paper.pdf`](theorems/23-binary-search-tree/paper.pdf) |
| 24 | **Euclidean & Extended Euclidean Algorithm: GCD, Bézout's Identity & Lamé's Bound** (Euclid ~300 BCE, Lamé 1844) | [`Theorem.lean`](theorems/24-euclid-gcd-extended/Theorem.lean) | [`proof.md`](theorems/24-euclid-gcd-extended/proof.md) | [`audit.md`](theorems/24-euclid-gcd-extended/audit.md) | [`paper.tex`](theorems/24-euclid-gcd-extended/paper.tex) · [`paper.pdf`](theorems/24-euclid-gcd-extended/paper.pdf) |
| 25 | **2-Approximation for Minimum Vertex Cover via Maximal Matching** (Gavril 1974, Yannakakis) | [`Theorem.lean`](theorems/25-vertex-cover-2-approx/Theorem.lean) | [`proof.md`](theorems/25-vertex-cover-2-approx/proof.md) | [`audit.md`](theorems/25-vertex-cover-2-approx/audit.md) | [`paper.tex`](theorems/25-vertex-cover-2-approx/paper.tex) · [`paper.pdf`](theorems/25-vertex-cover-2-approx/paper.pdf) |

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
