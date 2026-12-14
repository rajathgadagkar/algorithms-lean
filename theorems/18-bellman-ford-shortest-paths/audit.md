# Formal Verification Audit — Theorem 18: Bellman–Ford Algorithm

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/18-bellman-ford-shortest-paths/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.BellmanFord.bfDist_exact_at_most_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BellmanFord.walk_decompose_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BellmanFord.bellman_ford_no_neg_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BellmanFord.bellman_ford_neg_cycle_detection' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Round-`k` optimality, global optimality without negative cycles, and round-`n` negative-cycle detection | PASS | `bfDist_exact_at_most_k`, `walk_decompose_cycle`, `bellman_ford_no_neg_cycle`, `bellman_ford_neg_cycle_detection` |
