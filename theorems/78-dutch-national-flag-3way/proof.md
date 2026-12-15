# Dijkstra's Dutch National Flag (3-Way Partitioning)

## Historical Context

Proposed by Edsger W. Dijkstra in *A Discipline of Programming* (1976, Chapter 14), the **Dutch National Flag** problem asks to partition an array of pebbles colored red, white, and blue so that all red pebbles precede all white pebbles, which in turn precede all blue pebbles, using only constant auxiliary space and a single pass. Beyond its pedagogical role as a flagship example of loop-invariant-driven program derivation, Dijkstra's 3-way partition is the foundation of Bentley–McIlroy 3-way quicksort and modern dual-pivot quicksort implementations, which avoid quadratic degradation on inputs with many duplicate keys.

## Theorem Statement

Let `Color := red | white | blue` with the linear order `red ≤ white ≤ blue` induced by `Color.rank : Color → Nat` (`0, 1, 2`). Let `Sorted : List Color → Prop` denote non-decreasing order and `Perm xs ys` denote pointwise multiplicity equality (`∀ c, xs.count c = ys.count c`).

Define `DNFState := { arr : List Color, lo : Nat, mid : Nat, hi : Nat }` initialized at `DNFState.init xs := { arr := xs, lo := 0, mid := 0, hi := xs.length }`. Each step `dnfStep` inspects `arr[mid]?`:
- if `red`, swaps `arr[lo]` with `arr[mid]` and increments both `lo` and `mid`;
- if `white`, increments `mid`;
- if `blue`, decrements `hi` and swaps `arr[mid]` with `arr[hi - 1]`.

Let `dnfLoop` iterate `dnfStep` while `mid < hi ∧ mid < arr.length`, `dnfSteps` count iterations, and `dnfPartition xs := (dnfLoop (DNFState.init xs)).arr`.

**Theorem (Dutch National Flag Correctness & Exact Complexity).**
1. *(Loop Invariant Preservation)* `DNFInv orig st`—asserting `st.arr.length = orig.length`, `st.lo ≤ st.mid ≤ st.hi ≤ st.arr.length`, all indices `< st.lo` are `red`, all indices in `[st.lo, st.mid)` are `white`, all indices in `[st.hi, n)` are `blue`, and `Perm st.arr orig`—holds initially (`dnfInv_init`) and is preserved by every step (`dnfInv_step`).
2. *(Exact Termination in $n$ Steps)* `dnfLoop` terminates on every input, and `dnfSteps (DNFState.init xs) = xs.length`.
3. *(3-Way Partitioned & Sorted Output)* There exist `lo ≤ hi ≤ (dnfPartition xs).length` such that `[0, lo)` are `red`, `[lo, hi)` are `white`, and `[hi, n)` are `blue` (`dnfPartition_partitioned`). Consequently, `Sorted (dnfPartition xs)` (`dnfPartition_sorted`).
4. *(Exact Permutation Preservation)* `Perm (dnfPartition xs) xs`, i.e., every color occurs with the exact same multiplicity (`dnfPartition_perm`).

## Proof Overview

1. **Swap Primitives (`swap_length`, `swap_getElem?_i`, `swap_getElem?_j`, `swap_getElem?_other`, `swap_count`):** Swapping two in-bounds positions via `List.set` preserves length, exchanges the two target entries while leaving all other indices unchanged, and preserves exact element counts via the accounting identity `count_set_add`.
2. **Loop Invariant & Termination (`dnfStep_measure_lt`, `dnfStep_measure_eq`, `dnfInv_step`, `dnfLoop_inv_and_done`):** In all three color cases, the unclassified region size `hi - mid` decreases by exactly `1` (`dnfStep_measure_eq`), giving well-founded termination and exact step count `dnfSteps st = st.hi - st.mid` (`dnfSteps_eq_diff`), hence `dnfSteps (DNFState.init xs) = xs.length`. In each branch, case analysis on index regions shows `DNFInv` is preserved; at termination, `mid = hi`, closing the unclassified gap.
3. **Sortedness & Total Correctness (`sorted_of_pairwise_getElem?`, `dnfPartition_partitioned`, `dnfPartition_sorted`, `dnfPartition_correct`):** Once `mid = hi`, any pair `i < j` falls into weakly increasing color regions (`red ≤ white ≤ blue`), yielding `Sorted (dnfPartition xs)` together with `Perm (dnfPartition xs) xs`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.DutchNationalFlag`) |
|---|---|
| Colors & linear order `red ≤ white ≤ blue` | `Color`, `Color.rank`, `Color.le`, `red_le_white`, `white_le_blue` |
| Sortedness & multiplicity permutation | `Sorted`, `Perm` |
| In-place swap & count invariance | `swap`, `swap_length`, `swap_count` |
| 3-way partition state, step, loop, counter | `DNFState`, `dnfStep`, `dnfLoop`, `dnfSteps`, `dnfPartition` |
| (1) Loop invariant & preservation | `DNFInv`, `dnfInv_init`, `dnfInv_step`, `dnfLoop_inv_and_done` |
| (2) Exact $n$-step termination | `dnfStep_measure_eq`, `dnfSteps_eq_diff`, `dnfSteps_init` |
| (3) Partitioned & sorted output | `dnfPartition_partitioned`, `dnfPartition_sorted` |
| (4) Permutation preservation & combined theorem | `dnfPartition_perm`, `dnfPartition_correct` |
