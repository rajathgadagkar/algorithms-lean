# Online Paging & Cache Replacement: Marking / LRU $k$-Competitiveness

## Historical Context

In 1985, Daniel D. Sleator and Robert E. Tarjan founded **competitive analysis** of online algorithms by analyzing the **paging problem**: managing a fast cache of size $k$ serving an online sequence of memory page requests, compared against an omniscient offline optimal algorithm $\mathrm{OPT}$ (Belady's algorithm). Sleator and Tarjan proved that every **marking algorithm**—including **Least Recently Used (LRU)**, **Flush-When-Full (FWF)**, and **Mark**—is **$k$-competitive**, incurring at most $k \cdot \mathrm{OPT}(\sigma) + k$ page faults on every request sequence $\sigma$, which is best possible among all deterministic online paging algorithms.

## Theorem Statement

Let $k \ge 1$ be the cache capacity and $\sigma : \mathrm{List}\,\mathbb{N}$ be a finite page request sequence.
- `decomposePhases k reqs` partitions `reqs` greedily into maximal contiguous **phases** $P_1, \dots, P_m$, each non-empty with at most $k$ distinct pages (`numDistinct Pᵢ ≤ k`), such that for every $1 \le i < m$, $P_i \,\mathbin{+\!\!+}\, [P_{i+1}.\mathrm{head}]$ contains at least $k + 1$ distinct pages (`ValidPhases k`).
- A **Marking Algorithm** (`stepMarking`, `runMarking`, `markingFaults`) maintains a `MarkingState` consisting of `cache` (size $\le k$) and `marked` (a duplicate-free subset of `cache` of size $\le k$), parametrized by an arbitrary unmarked-eviction policy `evict` satisfying `ValidMarkingEvict k evict`. Whenever a marked page is requested, it is guaranteed to be in cache (0 faults); when an unmarked page is requested after $k$ pages are marked, all marks are cleared and a new phase begins.
- An **Offline Paging Execution** (`OfflineRun k C_in seq C_out faults`) models any offline algorithm maintaining a cache of size $\le k$: hits cost 0 faults without modifying the cache, while faults cost 1 fault and may transition to any cache of size $\le k$ containing the requested page.

**Theorem (Sleator–Tarjan $k$-Competitiveness).** For any cache size $k \ge 1$, any valid marking algorithm starting from an unmarked valid state (`MarkingInv k st`, `st.marked = []`), any request sequence `reqs`, and any offline execution `OfflineRun k C_in reqs C_out optFaults`:
1. *(Marking Phase Upper Bound)* `markingFaults k evict st reqs ≤ k * (decomposePhases k reqs).length`.
2. *(Offline Phase Lower Bound)* Over any block `seq` served from a cache `C_in` of size $\le k$ containing `q`, if `numDistinct (q :: seq) ≥ k + 1`, then `OPT` incurs at least $1$ fault on `seq`; across $m$ phases, `optFaults ≥ m - 1`.
3. *($k$-Competitiveness)* `markingFaults k evict st reqs ≤ k * optFaults + k`.

## Proof Overview

1. **Greedy Phase Decomposition (`decomposePhases_flatten`, `decomposePhases_valid`):** `buildPhasesAux` accumulates pages into the current phase until encountering a page `p ∉ seen` with `seen.length = k`, at which point `cur.reverse ++ [p]` has `k + 1` distinct pages (`numDistinct_eq_of_nodup_equiv`).
2. **Marking Invariant & Upper Bound (`stepMarking_preserves_inv`, `marking_buildPhases_bound`, `marking_phase_upper_bound`):** Because `evict` never evicts marked pages, `st.marked ⊆ st.cache` holds at every step. Consequently, requests to pages already in `st.marked` always hit (0 faults), and every fault adds a new page to `st.marked` (resetting precisely at phase boundaries). By induction on `reqs`, `markingFaults + seen.length ≤ k * phases.length`, yielding at most $k$ faults per phase.
3. **Offline Shifted-Phase Lower Bound (`offline_phase_lower_bound`, `offline_shifted_phases_bound`, `offline_phases_lower_bound`):** If `OfflineRun` incurs 0 faults on `seq`, its cache never changes and must contain every page of `seq` (`offlineRun_zero_faults`). By the duplicate-free subset length bound (`nodup_length_le_of_subset`), a cache of size $\le k$ already holding $q$ cannot serve a sequence `seq` with `numDistinct (q :: seq) ≥ k + 1` without faulting. Shifting each phase $P_i = q_i :: t_i$ to the disjoint block $t_i \,\mathbin{+\!\!+}\, [q_{i+1}]$ (for $1 \le i < m$), right after serving $q_i$ the offline cache contains $q_i$, forcing at least $1$ fault in each of the $m - 1$ disjoint shifted blocks (`optFaults ≥ m - 1`).
4. **Combining Bounds (`sleator_tarjan_k_competitive`):** For $m \ge 1$ phases, `markingFaults ≤ k * m = k * (m - 1) + k ≤ k * optFaults + k` (and for $m = 0$, `markingFaults = 0 ≤ k * optFaults + k`).

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.PagingLRU`) |
|---|---|
| Distinct page count & subset bound | `dedup`, `numDistinct`, `nodup_length_le_of_subset`, `numDistinct_le_of_subset` |
| Valid $k$-phase decomposition | `ValidPhases`, `buildPhasesAux`, `decomposePhases`, `decomposePhases_valid` |
| Marking algorithm state & step | `MarkingState`, `ValidMarkingEvict`, `MarkingInv`, `stepMarking`, `runMarking`, `markingFaults` |
| Marking invariant preservation | `stepMarking_preserves_inv` |
| (1) Marking phase upper bound | `marking_buildPhases_bound`, `marking_phase_upper_bound` |
| General offline paging execution | `OfflineRun`, `offlineRun_split`, `offlineRun_zero_faults` |
| (2) Offline phase & multi-phase lower bounds | `offline_phase_lower_bound`, `offline_shifted_phases_bound`, `offline_phases_lower_bound` |
| (3) Sleator–Tarjan $k$-competitiveness | `sleator_tarjan_k_competitive` |
