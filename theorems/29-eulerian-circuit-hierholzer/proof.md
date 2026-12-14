# Eulerian Circuit Theorem (Even-Degree Characterization)

## Historical Context

In 1736, Leonhard Euler solved the Seven Bridges of Königsberg problem, inaugurating graph theory and proving that a finite multigraph admitting a closed walk traversing every edge exactly once (an **Eulerian circuit**) must have even degree at every vertex. Over a century later, Carl Hierholzer (1873, published posthumously) completed the characterization by proving the converse constructively: every connected finite multigraph whose vertices all have even degree admits an Eulerian circuit, obtained by iteratively extracting closed trails and splicing them together at shared vertices in linear time.

## Theorem Statement

Represent a finite undirected multigraph (allowing parallel edges and self-loops) as an edge list `E : List Edge` where `Edge := Nat × Nat`. Define `deg E x` as the sum over edges in `E` of their incidence count at `x` (a self-loop `(x, x)` contributes `2`), and `AllEvenDeg E := ∀ x, deg E x % 2 = 0`. A trail `IsTrail u v T` traverses edges `T` sequentially from `u` to `v` (each edge traversed forward or backward), and `IsEulerianCircuit E s T` means `IsTrail s s T ∧ List.Perm T E`. Let `IsConnected E` assert that any two vertices of positive degree are connected by a path in `E`.

**Theorem (Euler 1736, Hierholzer 1873).**
1. **Necessity (`eulerian_necessity`):** If `IsEulerianCircuit E s T`, then `AllEvenDeg E`.
2. **Trail Splicing (`closedTrail_splice`):** If `T1` is a closed trail based at `s` visiting vertex `x` (`0 < deg T1 x`), and `T2` is a closed trail based at `x`, then splicing `T2` into `T1` at `x` yields a closed trail `T'` based at `s` with `List.Perm T' (T1 ++ T2)`.
3. **Hierholzer Cycle Extraction (`hierholzer_cycle_extract`):** If `AllEvenDeg E` and `0 < deg E s`, then there exist a nonempty closed trail `T` based at `s` and a remainder `R` with `List.Perm (T ++ R) E` and `AllEvenDeg R`.
4. **Sufficiency (`eulerian_sufficiency`):** If `AllEvenDeg E`, `IsConnected E`, and `0 < deg E s`, then there exists an Eulerian circuit `T` of `E` based at `s`.
5. **Full Characterization (`eulerian_iff_connected_even`):** For any vertex `s` with `0 < deg E s`,
   $$(\exists T,\; \mathrm{IsEulerianCircuit}\; E\; s\; T) \iff (\mathrm{AllEvenDeg}\; E \land \mathrm{IsConnected}\; E).$$

## Proof Overview

1. **Trail Degree Parity (`isTrail_deg_parity` & `eulerian_necessity`):**
   Induction on `IsTrail u v T` shows `(deg T x + [u = x] + [v = x]) % 2 = 0` for all `x`. For a closed trail (`u = v`), `deg T x` is even everywhere. Since `deg` is invariant under `List.Perm`, any graph with an Eulerian circuit has all even degrees, and removing a closed trail preserves even degrees (`remove_closedTrail_even_deg`).

2. **Splitting & Splicing (`IsTrail.split_at`, `closedTrail_splice`):**
   Any trail visiting `x` (`0 < deg T x`) splits into `T = A ++ B` at `x`. Inserting a closed trail `T2` based at `x` produces `A ++ T2 ++ B`, a closed trail whose edge multiset is a permutation of `T ++ T2`.

3. **Cycle Extraction (`extend_to_closed_aux`, `hierholzer_cycle_extract`):**
   Starting from any edge incident to `s`, maintain a nonempty trail `T : IsTrail s u T` and remaining edges `R` with `List.Perm (T ++ R) E`. Whenever `u ≠ s`, `deg T u` is odd while `deg E u = deg T u + deg R u` is even, forcing `deg R u > 0`. Extracting an incident edge from `R` strictly decreases `R.length` until `u = s`.

4. **Iterative Splicing & Sufficiency (`exists_bridge_vertex`, `hierholzer_absorb`, `eulerian_sufficiency`):**
   Starting from an extracted closed trail `T0`, as long as `R` is nonempty, connectivity of `E` provides a path from `s` (`deg T s > 0`) to an endpoint of an edge in `R` (`deg R > 0`). Along this path, some bridge vertex `x` has both `deg T x > 0` and `deg R x > 0`. Extracting a nonempty closed trail `C` from the even-degree remainder `R` at `x` and splicing `C` into `T` strictly reduces `|R|` until `R = []`.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Undirected edge & vertex degree | `Algorithms.EulerianCircuit.Edge`, `edgeDeg`, `deg` |
| Even-degree & connectivity predicates | `AllEvenDeg`, `ReachE`, `IsConnected` |
| Explicit trail & Eulerian circuit | `IsTrail`, `IsEulerianCircuit` |
| Necessity (even degrees) | `eulerian_necessity` |
| Trail splitting & Hierholzer splicing | `IsTrail.split_at`, `closedTrail_splice` |
| Hierholzer cycle extraction lemma | `hierholzer_cycle_extract` |
| Sufficiency (Hierholzer's algorithm) | `eulerian_sufficiency` |
| Full Euler–Hierholzer characterization | `eulerian_iff_connected_even` |
