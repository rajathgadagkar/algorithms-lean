# Formal Verification Audit — Theorem 17: Dijkstra's Algorithm

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/17-dijkstra-shortest-paths/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.DijkstraShortestPaths.dijkstra_invariant_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.DijkstraShortestPaths.dijkstra_optimal_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.DijkstraShortestPaths.dijkstra_unreachable_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.DijkstraShortestPaths.dijkstra_total_optimality' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Settled-set invariant & total optimality after `n` iterations | PASS | `dijkstra_invariant_preserved`, `dijkstra_optimal_reachable`, `dijkstra_unreachable_none`, `dijkstra_total_optimality` |
