# Formal Verification Audit — Theorem 16: Topological Sorting & Acyclicity Characterization of DAGs

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/16-topological-sort-dag/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.TopologicalSortDAG.exists_source_of_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TopologicalSortDAG.isDAG_of_topoOrder' does not depend on any axioms
'Algorithms.TopologicalSortDAG.topoOrder_of_isDAG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TopologicalSortDAG.dag_iff_topoOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TopologicalSortDAG.topoOrder_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Full iff characterization & constructive source-peeling | PASS | `dag_iff_topoOrder`, `exists_source_of_dag`, `topoOrder_of_isDAG`, `topoOrder_bijective` |
