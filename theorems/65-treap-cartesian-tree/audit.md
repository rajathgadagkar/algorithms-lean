# Audit Report — Theorem 65: Treap / Cartesian Tree — Split-Merge Invariants & Structural Uniqueness

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:**
  ```bash
  lean theorems/65-treap-cartesian-tree/Theorem.lean
  ```

## Axiom Audit (`#print axioms`)

```text
'Algorithms.TreapCartesianTree.mem_split_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.mem_split_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.split_isTreap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.mem_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.merge_isTreap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.mem_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.insert_isTreap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.mem_delete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.delete_isTreap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.TreapCartesianTree.cartesian_tree_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status |
|---|---|
| Zero `sorry` / `sorryAx` | Pass |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass |
| Zero custom `axiom` declarations | Pass |
| Zero external dependencies (no Mathlib) | Pass |
| Zero compiler warnings | Pass |
| Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`) | Pass |
