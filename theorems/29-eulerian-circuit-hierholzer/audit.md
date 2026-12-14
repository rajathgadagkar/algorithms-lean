# Formal Verification Audit — Theorem 29: Eulerian Circuit Theorem (Hierholzer)

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/29-eulerian-circuit-hierholzer/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.EulerianCircuit.eulerian_necessity' depends on axioms: [propext, Quot.sound]
'Algorithms.EulerianCircuit.closedTrail_splice' depends on axioms: [propext, Quot.sound]
'Algorithms.EulerianCircuit.hierholzer_cycle_extract' depends on axioms: [propext, Quot.sound]
'Algorithms.EulerianCircuit.eulerian_sufficiency' depends on axioms: [propext, Quot.sound]
'Algorithms.EulerianCircuit.eulerian_iff_connected_even' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only constructive core axioms (`propext`, `Quot.sound`) — not even `Classical.choice` |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Necessity, cycle extraction, trail splicing, sufficiency, and full iff characterization | PASS | `eulerian_necessity`, `closedTrail_splice`, `hierholzer_cycle_extract`, `eulerian_sufficiency`, `eulerian_iff_connected_even` |
