# Sliding Window Maximum via Monotonic Deque

## Historical Context

Computing the maximum over every contiguous sliding window of length $k$ in an array of length $n$ arises across signal processing, image morphology, time-series analysis, and dynamic programming optimizations. Joseph Gil and Michael Werman (1993) and Daniel Lemire (2006) showed that maintaining a double-ended queue (deque) of candidate indices with strictly decreasing values solves all $n$ windows in $O(n)$ total time—independent of the window width $k$—because every index is pushed onto the deque once and popped at most once.

## Theorem Statement

Let `a : Nat → Nat` be an infinite sequence of natural numbers and `k : Nat` be a window width with `1 ≤ k`. Define `winLo k i := i + 1 - k` and `windowMax a k i := rangeMax a (winLo k i) (i - winLo k i)`, the exact maximum of `a j` over `j ∈ [winLo k i, i]`.

Maintain `DequeState := { dq : List Nat, totalOps : Nat }` starting at `DequeState.init := { dq := [], totalOps := 0 }`. At step `i`, `stepDeque a k i st`:
1. pops all expired indices `< winLo k i` from the front (`popFrontExpired`);
2. pops all indices `j` with `a j ≤ a i` from the back (`popBackLE`);
3. pushes `i` onto the back, adding `pops1 + pops2 + 1` to `totalOps`.

Let `runDeque a k n` execute `stepDeque` for indices `0, 1, ..., n - 1`.

**Theorem (Monotonic Deque Invariant, Correctness & Linear Amortized Complexity).**
1. *(Deque Invariant)* For every `n : Nat` and `1 ≤ k`, `(runDeque a k (n + 1)).dq` satisfies `DequeInv a k n`:
   - `dq ≠ []`;
   - every `j ∈ dq` lies in `[winLo k n, n]`;
   - indices in `dq` are strictly increasing (`StrictlyInc dq`);
   - values along `dq` are strictly decreasing (`StrictlyDec a dq`);
   - *(Dominance)* for every `j ∈ [winLo k n, n]`, there exists `d ∈ dq` with `j ≤ d` and `a j ≤ a d`.
2. *(Exact Window Maximum at Front)* For every `i : Nat` and `1 ≤ k`, there exist `m, rest` such that `(runDeque a k (i + 1)).dq = m :: rest` and `a m = windowMax a k i`.
3. *(Exact Potential Identity & Linear Op Bound)* For every `n, k : Nat`,
   `(runDeque a k n).totalOps + (runDeque a k n).dq.length = 2 * n`,
   and consequently `(runDeque a k n).totalOps ≤ 2 * n`.

## Proof Overview

1. **Pop Specifications (`popFrontExpired_spec`, `popBackRev_spec`, `popBackLE_spec`):** Structural induction shows `popFrontExpired lo dq` splits `dq = expired ++ dq1` with all elements of `expired` strictly `< lo` and head of `dq1` (if nonempty) `≥ lo`, while `popBackLE a v dq1` splits `dq1 = dq2 ++ dropped` with all elements of `dropped` having value `≤ v` and last element of `dq2` (if nonempty) having value `> v`.
2. **Invariant Preservation (`dequeInv_step_zero`, `dequeInv_step_succ`, `runDeque_inv`):** Since `dq2` is a contiguous sublist of `dq`, strict index monotonicity and strict value anti-monotonicity are inherited, and appending `i + 1` preserves both because all elements of `dq2` are `≤ i < i + 1` and the back of `dq2` (if any) has value `> a (i + 1)`. For dominance of any `j ∈ [winLo k (i + 1), i]`, the previous dominating index `d ≥ j ≥ winLo k (i + 1)` cannot be popped from the front; if `d` is popped from the back, then `a d ≤ a (i + 1)`, so `i + 1` dominates `j`.
3. **Exact Window Maximum (`eq_windowMax_of_mem_of_max`, `runDeque_front_eq_windowMax`):** By `StrictlyDec`, the front index `m` maximizes `a` over all `d ∈ dq`; combined with dominance, `a m` dominates every index in `[winLo k i, i]`, so `a m = windowMax a k i`.
4. **Amortized Potential Analysis (`stepDeque_ops_potential`, `runDeque_ops_potential`, `runDeque_ops_le_two_n`):** Each step pops `p₁ + p₂` elements and pushes `1`, so `dq'.length + (p₁ + p₂) = dq.length + 1` and `totalOps' + dq'.length = totalOps + dq.length + 2`. Induction on `n` yields `totalOps + dq.length = 2 * n`, hence `totalOps ≤ 2 * n`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.SlidingWindowMonotonicDeque`) |
|---|---|
| Window lower bound & exact window max | `winLo`, `rangeMax`, `windowMax`, `eq_windowMax_of_mem_of_max` |
| Strict index / value monotonicity | `StrictlyInc`, `StrictlyDec`, `strictlyDec_head_ge_mem` |
| Front/back pops & deque transition | `popFrontExpired`, `popBackLE`, `DequeState`, `stepDeque`, `runDeque` |
| (1) Full deque invariant & preservation | `DequeInv`, `dequeInv_step_zero`, `dequeInv_step_succ`, `runDeque_inv` |
| (2) Exact window maximum at deque front | `runDeque_front_eq_windowMax` |
| (3) Amortized potential & `≤ 2 * n` op bound | `stepDeque_ops_potential`, `runDeque_ops_potential`, `runDeque_ops_le_two_n` |
