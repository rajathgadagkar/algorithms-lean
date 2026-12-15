# Verification Audit — Theorem 83: Tree Diameter via Two-Sweep Farthest-Node Algorithm

- **File:** `theorems/83-tree-diameter-double-bfs/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'Algorithms.TreeDiameterDoubleBFS.unique_simple_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreeDiameterDoubleBFS.tree_median' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreeDiameterDoubleBFS.tree_four_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreeDiameterDoubleBFS.double_sweep_diameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreeDiameterDoubleBFS.doubleSweepDiameter_eq_diameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Completely self-contained over simple undirected graphs on `Fin n`. |
| Faithful definitions | Pass | Connected acyclic `Tree n`, unique simple-path `dist`, `eccentricity`, `diameter`, Buneman 4-point proof of `double_sweep_diameter`, and end-to-end `doubleSweepDiameter_eq_diameter`. |
