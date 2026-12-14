# Audit Report: Quicksort — Partition Invariant & Total Correctness

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **External Dependencies**: None (pure Lean 4 core)
- **Compilation Status**: Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Verification

Exact output of `lean /home/antigravity/algorithms-lean/theorems/04-quicksort/Theorem.lean`:

```text
'Algorithms.Quicksort.partition_le' does not depend on any axioms
'Algorithms.Quicksort.partition_gt' depends on axioms: [propext, Quot.sound]
'Algorithms.Quicksort.partition_count' depends on axioms: [propext, Quot.sound]
'Algorithms.Quicksort.partition_length' depends on axioms: [propext, Quot.sound]
'Algorithms.Quicksort.quicksort_sorted' depends on axioms: [propext, Quot.sound]
'Algorithms.Quicksort.quicksort_perm' depends on axioms: [propext, Quot.sound]
'Algorithms.Quicksort.quicksort_length' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero external imports (pure Lean 4) | Pass | No `import` statements |
| Zero `sorry` / `sorryAx` | Pass | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Verified via `#print axioms` |
| Zero custom `axiom` declarations | Pass | Only standard kernel axioms (`propext`, `Quot.sound`) |
| Zero compiler warnings | Pass | Clean `lean` invocation with exit code 0 |
| Well-founded termination on length | Pass | Proved via `partition_length` |
