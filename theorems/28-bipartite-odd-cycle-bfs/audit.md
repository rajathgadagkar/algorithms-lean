# Formal Verification Audit — Theorem 28: Bipartite Graph Characterization

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/28-bipartite-odd-cycle-bfs/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.BipartiteOddCycle.twoColorable_no_odd_closed_walk' depends on axioms: [propext, Quot.sound]
'Algorithms.BipartiteOddCycle.bfsDist_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BipartiteOddCycle.bfsParityColor_isTwoColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BipartiteOddCycle.bipartite_iff_no_odd_closed_walk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Full iff characterization via BFS distance parity coloring | PASS | `twoColorable_no_odd_closed_walk`, `bfsDist_spec`, `bfsParityColor_isTwoColoring`, `bipartite_iff_no_odd_closed_walk` |
