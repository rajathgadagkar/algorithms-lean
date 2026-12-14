# Verification Audit — Theorem 50: 2D Convex Hull (Andrew's Monotone Chain)

- **File:** `theorems/50-convex-hull-monotone-chain/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'Algorithms.ConvexHullMonotoneChain.orient_antisymm' depends on axioms: [propext, Quot.sound]
'Algorithms.ConvexHullMonotoneChain.orient_cyclic' depends on axioms: [propext, Quot.sound]
'Algorithms.ConvexHullMonotoneChain.orient_translate' depends on axioms: [propext, Quot.sound]
'Algorithms.ConvexHullMonotoneChain.buildLowerHull_isLowerChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.ConvexHullMonotoneChain.buildLowerHull_envelope_containment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Completely self-contained over exact integer points `Int × Int`. |
| Faithful definitions | Pass | Exact cross-product orientation `orient`, lexicographic order `ptLt`, Andrew's Monotone Chain stack builder `buildLowerHull`, strict convexity invariant `IsLowerChain`, and full envelope containment proof. |
