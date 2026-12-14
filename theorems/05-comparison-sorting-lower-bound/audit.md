# Audit Report: Information-Theoretic $\Omega(n \log n)$ Lower Bound for Comparison Sorting

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **External Dependencies**: None (pure Lean 4 core)
- **Compilation Status**: Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Verification

Exact output of `lean /home/antigravity/algorithms-lean/theorems/05-comparison-sorting-lower-bound/Theorem.lean`:

```text
'Algorithms.ComparisonSortingLowerBound.leaves_le_pow_depth' depends on axioms: [propext, Quot.sound]
'Algorithms.ComparisonSortingLowerBound.distinguish_le_pow_depth' depends on axioms: [propext, Quot.sound]
'Algorithms.ComparisonSortingLowerBound.length_allPerms' depends on axioms: [propext, Quot.sound]
'Algorithms.ComparisonSortingLowerBound.nodup_allPerms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.ComparisonSortingLowerBound.comparison_sorting_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.ComparisonSortingLowerBound.pow_half_le_factorial' depends on axioms: [propext, Quot.sound]
'Algorithms.ComparisonSortingLowerBound.comparison_sorting_lower_bound_stirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero external imports (pure Lean 4) | Pass | No `import` statements |
| Zero `sorry` / `sorryAx` | Pass | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Verified via `#print axioms` |
| Zero custom `axiom` declarations | Pass | Only standard kernel axioms |
| Zero compiler warnings | Pass | Clean `lean` invocation with exit code 0 |
| Full decision-tree & permutation model | Pass | Proves both $n! \le 2^{\mathrm{depth}(t)}$ and $(n/2)^{n/2} \le 2^{\mathrm{depth}(t)}$ |
