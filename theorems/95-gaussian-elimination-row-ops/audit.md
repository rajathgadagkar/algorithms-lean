# Verification Audit — Gaussian Elimination: Row-Operation Invariance & Back-Substitution

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source File:** `theorems/95-gaussian-elimination-row-ops/Theorem.lean`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.GaussianElimination.swapRows_preserves_solves' depends on axioms: [propext, Quot.sound]
'Algorithms.GaussianElimination.scaleRow_preserves_solves' depends on axioms: [propext, Quot.sound]
'Algorithms.GaussianElimination.addScaledRow_preserves_solves' depends on axioms: [propext, Quot.sound]
'Algorithms.GaussianElimination.applyRowOps_preserves_solves' depends on axioms: [propext, Quot.sound]
'Algorithms.GaussianElimination.backSubst_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.GaussianElimination.backSubst_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.GaussianElimination.gaussian_elimination_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status |
|---|---|
| Zero `sorry` / `sorryAx` | Passed |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Passed |
| Zero custom `axiom` declarations | Passed |
| Zero external dependencies (no Mathlib) | Passed |
| Zero compiler warnings | Passed |
| Termination formally verified | Passed |
