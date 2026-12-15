# Bin Packing: Next-Fit & First-Fit 2-Approximation

## Historical Context

The 1D Bin Packing problem—packing items of sizes $0 < s_i \le C$ into the minimum number of bins of capacity $C$—was one of the earliest NP-hard problems analyzed from the perspective of approximation algorithms. Jeffrey D. Ullman (1971) and David S. Johnson (1973) established the foundational worst-case guarantees for online greedy heuristics: **Next-Fit** (which maintains only one open bin) and **First-Fit** (which scans all open bins and places each item in the first bin where it fits) both use at most $2 \cdot \mathrm{OPT}$ bins on every instance.

## Theorem Statement

Let $C \in \mathbb{N}$ be the bin capacity and let `items : List Nat` satisfy `ValidItems C items` (every item $s \in \mathrm{items}$ satisfies $0 < s \le C$). A bin packing `bins : List (List Nat)` is valid (`ValidPacking C items bins`) if every bin $b \in \mathrm{bins}$ satisfies $\mathrm{listSum}\,b \le C$ and $\mathrm{totalLoad}\,\mathrm{bins} = \mathrm{listSum}\,\mathrm{items}$.

**Theorem (Volume Lower Bound, Next-Fit & First-Fit 2-Approximation).** For any valid item list `items` and any valid bin packing `opt`:
1. *(Volume Lower Bound)* $\mathrm{listSum}\,\mathrm{items} \le C \cdot \mathrm{opt.length}$.
2. *(Next-Fit Fullness & 2-Approximation)* Every adjacent pair of bins in `nextFit C items` has combined load strictly exceeding $C$ (`AdjacentFull C (nextFit C items)`), and
   $$(\mathrm{nextFit}\;C\;\mathrm{items}).\mathrm{length} \le 2 \cdot \mathrm{opt.length}.$$
3. *(First-Fit Fullness & 2-Approximation)* Every pair of distinct bins in `firstFit C items` has combined load strictly exceeding $C$ (`PairwiseFull C (firstFit C items)`), hence at most one bin has load $\le \lfloor C / 2 \rfloor$ (`at_most_one_half_full`), and
   $$(\mathrm{firstFit}\;C\;\mathrm{items}).\mathrm{length} \le 2 \cdot \mathrm{opt.length}.$$

## Proof Overview

1. **Volume Lower Bound (`volume_lower_bound`):** Summing the capacity inequality $\mathrm{listSum}\,b \le C$ across all bins $b \in \mathrm{opt}$ immediately gives $\mathrm{listSum}\,\mathrm{items} = \mathrm{totalLoad}\,\mathrm{opt} \le C \cdot \mathrm{opt.length}$.
2. **Pairing Lemma (`adjacentFull_load_lower_bound`, `two_approx_of_adjacentFull`):** For any non-empty packing `bins` with strictly positive bin loads (`AllPositive bins`) and adjacent fullness (`AdjacentFull C bins`), pairing consecutive bins by two-step induction proves $C \cdot \lfloor \mathrm{bins.length} / 2 \rfloor < \mathrm{totalLoad}\,\mathrm{bins}$. Combining with the volume lower bound gives $\lfloor \mathrm{bins.length} / 2 \rfloor < \mathrm{opt.length}$, hence $\mathrm{bins.length} \le 2 \cdot \mathrm{opt.length}$.
3. **Next-Fit Invariants (`nextFitStep_invariants`, `nextFit_invariants`, `nextFit_two_approx`):** Whenever Next-Fit opens a new bin `[s]` because `s` did not fit into the previous open bin `b`, we have $\mathrm{listSum}\,b + s > C$; inserting into the head bin only increases its load, preserving `AdjacentFull`.
4. **First-Fit Invariants (`firstFitInsert_mem_bound`, `firstFitInsert_invariants`, `firstFit_invariants`, `firstFit_two_approx`):** Whenever First-Fit skips bin `b` to insert `s` into a later bin, $\mathrm{listSum}\,b + s > C$. Any bin in the recursive tail is either a newly opened bin `[s]` (sum with `b` is $> C$) or an existing bin whose load did not decrease (sum with `b` remains $> C$). Thus `PairwiseFull` is preserved, which directly implies both `at_most_one_half_full` and `AdjacentFull`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.BinPacking`) |
|---|---|
| List sum and total packing load | `listSum`, `totalLoad` |
| Valid items ($0 < s \le C$) and valid packing | `ValidItems`, `ValidPacking`, `AllPositive` |
| Adjacent fullness & pairwise fullness | `AdjacentFull`, `PairwiseFull`, `pairwiseFull_implies_adjacentFull` |
| At most one bin has load $\le \lfloor C / 2 \rfloor$ | `at_most_one_half_full` |
| (1) Volume lower bound | `volume_lower_bound` |
| Pairing lower bound & general 2-approx lemma | `adjacentFull_load_lower_bound`, `two_approx_of_adjacentFull` |
| (2) Next-Fit algorithm & 2-approximation | `nextFitStep`, `nextFit`, `nextFit_invariants`, `nextFit_two_approx` |
| (3) First-Fit algorithm & 2-approximation | `firstFitInsert`, `firstFit`, `firstFit_invariants`, `firstFit_two_approx` |
