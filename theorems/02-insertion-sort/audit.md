# Audit Report: Insertion Sort — Total Correctness, Permutation & Stability

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **External Dependencies**: None (pure Lean 4 core)
- **Compilation Status**: Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Verification

Exact output of `lean /home/antigravity/algorithms-lean/theorems/02-insertion-sort/Theorem.lean`:

```text
'Algorithms.InsertionSort.insertionSort_sorted' depends on axioms: [propext, Quot.sound]
'Algorithms.InsertionSort.insertionSort_perm' does not depend on any axioms
'Algorithms.InsertionSort.insertionSort_count' depends on axioms: [propext, Quot.sound]
'Algorithms.InsertionSort.insertionSort_length' depends on axioms: [propext]
'Algorithms.InsertionSort.insertionSort_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero external imports (pure Lean 4) | Pass | No `import` statements |
| Zero `sorry` / `sorryAx` | Pass | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Verified via `#print axioms` |
| Zero custom `axiom` declarations | Pass | Only standard kernel axioms |
| Zero compiler warnings | Pass | Clean `lean` invocation with exit code 0 |
| Polymorphic keyed stability verified | Pass | Proved for arbitrary `α` and `key : α → Nat` |
