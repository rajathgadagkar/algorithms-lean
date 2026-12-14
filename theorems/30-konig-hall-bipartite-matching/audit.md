# Formal Verification Audit — Theorem 30: Hall's Marriage Theorem & König's Minimax Theorem

## Build & Toolchain Metadata

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Verification Command:** `lean theorems/30-konig-hall-bipartite-matching/Theorem.lean`
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Footprint (`#print axioms`)

```text
'Algorithms.KonigHall.weak_duality' depends on axioms: [propext, Quot.sound]
'Algorithms.KonigHall.berge_augment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.KonigHall.konig_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.KonigHall.hall_marriage_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | No kernel bypasses used |
| Zero custom `axiom` declarations | PASS | Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) |
| Zero external packages (no Mathlib) | PASS | Pure Lean 4 core |
| Zero compiler warnings | PASS | Clean exit code 0 |
| Weak duality, Berge augmentation, König's Minimax Theorem, and Hall's Marriage Theorem | PASS | `weak_duality`, `berge_augment`, `konig_theorem`, `hall_marriage_theorem` |
