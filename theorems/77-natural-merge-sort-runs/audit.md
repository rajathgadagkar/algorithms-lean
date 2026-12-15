# Verification Audit — Natural Merge Sort & Monotone Run Decomposition

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source File:** `theorems/77-natural-merge-sort-runs/Theorem.lean`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.NaturalMergeSort.splitRuns_nonempty_and_sorted' depends on axioms: [propext]
'Algorithms.NaturalMergeSort.splitRuns_flatten' depends on axioms: [propext]
'Algorithms.NaturalMergeSort.splitRuns_maximal' depends on axioms: [propext, Quot.sound]
'Algorithms.NaturalMergeSort.naturalMergeSort_correct' depends on axioms: [propext, Quot.sound]
'Algorithms.NaturalMergeSort.splitRuns_sorted_adaptive' depends on axioms: [propext, Quot.sound]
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
