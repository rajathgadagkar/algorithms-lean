# Audit Report: Rabin–Karp String Matching & Rolling Hash Invariant

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `PATH="$HOME/.elan/bin:$PATH" lean /home/antigravity/algorithms-lean/theorems/44-rabin-karp-rolling-hash/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.RabinKarpRollingHash.polyHash_eq_polyVal_mod' depends on axioms: [propext]
'Algorithms.RabinKarpRollingHash.polyHash_eq_of_eq' does not depend on any axioms
'Algorithms.RabinKarpRollingHash.rollHash_invariant' depends on axioms: [propext, Quot.sound]
'Algorithms.RabinKarpRollingHash.rabinKarp_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `polyHash_eq_polyVal_mod`, `polyHash_eq_of_eq`, `rollHash_invariant`, `rabinKarp_mem_iff` |
