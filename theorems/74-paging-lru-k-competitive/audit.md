# Verification Audit — Online Paging & Cache Replacement: Marking / LRU k-Competitiveness

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source File:** `theorems/74-paging-lru-k-competitive/Theorem.lean`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.PagingLRU.decomposePhases_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.PagingLRU.marking_phase_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.PagingLRU.offline_phase_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.PagingLRU.offline_phases_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.PagingLRU.sleator_tarjan_k_competitive' depends on axioms: [propext, Classical.choice, Quot.sound]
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
