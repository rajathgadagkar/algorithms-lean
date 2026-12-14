# Formal Verification Audit — Theorem 19: Minimum Spanning Trees (Cut & Cycle Properties)

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/19-mst-cut-cycle-properties/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.MSTCutCycle.tree_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MSTCutCycle.cut_property_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MSTCutCycle.cut_property_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MSTCutCycle.cycle_property' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MSTCutCycle.safe_edge_of_min_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Exchange lemma, Cut Property, Cycle Property, and Kruskal/Prim safe-edge soundness | PASS | `tree_exchange`, `cut_property_exists`, `cut_property_unique`, `cycle_property`, `safe_edge_of_min_cut` |
