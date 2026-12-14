# Verification Audit — Fractional Knapsack: Greedy Ratio-Order Optimality

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.FractionalKnapsack.greedyKnapsack_feasible' depends on axioms: [propext, Quot.sound]
'Algorithms.FractionalKnapsack.greedyKnapsack_duality_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.FractionalKnapsack.fractional_knapsack_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status |
|---|---|
| Zero `sorry` / `sorryAx` | Passed |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Passed |
| Zero custom `axiom` declarations | Passed |
| Zero external dependencies (no Mathlib) | Passed |
| Zero compiler warnings | Passed |
| Exact rational arithmetic (zero floating point) | Passed |
