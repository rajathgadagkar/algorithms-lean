# Verification Audit — Theorem 85: Tree Euler Tour Flattening & Subtree-Interval Bijection

- **File:** `theorems/85-euler-tour-subtree-flattening/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'Algorithms.EulerTourSubtreeFlattening.tin_le_tout' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.EulerTourSubtreeFlattening.interval_size_eq_subtree_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.EulerTourSubtreeFlattening.euler_parenthesis_nesting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.EulerTourSubtreeFlattening.inSubtree_iff_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.EulerTourSubtreeFlattening.inSubtree_iff_tin_in_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Completely self-contained over inductive rose trees `Tree α`. |
| Faithful definitions | Pass | Exact computable DFS Euler tour `eulerTourAux` / `eulerTour` with `tin` / `tout`, proving `tin_le_tout`, `interval_size_eq_subtree_size`, `euler_parenthesis_nesting`, `inSubtree_iff_interval`, and `inSubtree_iff_tin_in_range`. |
