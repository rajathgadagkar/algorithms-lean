# Audit Report: Fermat's Little Theorem & Miller–Rabin Soundness

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `lean theorems/69-miller-rabin-fermat-primality/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.MillerRabinFermat.euclid_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MillerRabinFermat.fermat_little_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MillerRabinFermat.sqrt_one_mod_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MillerRabinFermat.miller_rabin_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.MillerRabinFermat.miller_rabin_composite_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `euclid_lemma`, `fermat_little_theorem`, `sqrt_one_mod_prime`, `miller_rabin_sound`, `miller_rabin_composite_cert` |
