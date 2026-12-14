# Formal Verification Audit — Theorem 26: Floyd–Warshall All-Pairs Shortest Paths

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/26-floyd-warshall-apsp/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.FloydWarshall.fwDist_exact_under' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.FloydWarshall.floyd_warshall_apsp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.FloydWarshall.floyd_warshall_neg_cycle_detection' depends on axioms: [propext, Quot.sound]
'Algorithms.FloydWarshall.floyd_warshall_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| $k$-intermediate invariant, APSP optimality, negative-cycle detection, and triangle inequality | PASS | `fwDist_exact_under`, `floyd_warshall_apsp`, `floyd_warshall_neg_cycle_detection`, `floyd_warshall_triangle` |
