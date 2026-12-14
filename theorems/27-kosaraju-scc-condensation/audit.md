# Formal Verification Audit — Theorem 27: Strongly Connected Components & DAG Condensation

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/27-kosaraju-scc-condensation/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.KosarajuSCC.sameSCC_equivalence' does not depend on any axioms
'Algorithms.KosarajuSCC.transpose_reach_iff' does not depend on any axioms
'Algorithms.KosarajuSCC.transpose_sameSCC_iff' depends on axioms: [propext]
'Algorithms.KosarajuSCC.condReach_iff_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.KosarajuSCC.condensation_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.KosarajuSCC.condensation_no_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.KosarajuSCC.kosaraju_source_scc_transpose_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Equivalence, transpose invariance, condensation DAG acyclicity, and Kosaraju extraction | PASS | `sameSCC_equivalence`, `transpose_sameSCC_iff`, `condensation_acyclic`, `condensation_no_cycle`, `kosaraju_source_scc_transpose_reach` |
