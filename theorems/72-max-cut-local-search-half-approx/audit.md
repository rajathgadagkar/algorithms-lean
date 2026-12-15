# Verification Audit — Max-Cut 1/2-Approximation via Local-Search Flip

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source File:** `theorems/72-max-cut-local-search-half-approx/Theorem.lean`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.MaxCutLocalSearch.handshaking_deg' depends on axioms: [propext, Quot.sound]
'Algorithms.MaxCutLocalSearch.cutSize_flip' depends on axioms: [propext, Quot.sound]
'Algorithms.MaxCutLocalSearch.localSearchMaxCut_locally_optimal' depends on axioms: [propext, Quot.sound]
'Algorithms.MaxCutLocalSearch.locally_optimal_half_edges' depends on axioms: [propext, Quot.sound]
'Algorithms.MaxCutLocalSearch.max_cut_local_search_half_approx' depends on axioms: [propext, Quot.sound]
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
