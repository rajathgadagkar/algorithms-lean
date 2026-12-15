# Audit Report: Aho–Corasick Automaton (Failure-Link Longest-Suffix Invariant & Output-Chain Completeness)

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `lean theorems/88-aho-corasick-failure-automaton/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.AhoCorasick.run_eq_longestSuffixState' depends on axioms: [propext, Quot.sound]
'Algorithms.AhoCorasick.run_longest_suffix_invariant' depends on axioms: [propext, Quot.sound]
'Algorithms.AhoCorasick.inFailChain_iff_isSuffix' depends on axioms: [propext, Quot.sound]
'Algorithms.AhoCorasick.output_chain_completeness' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Quot.sound]` |
| Zero `partial` / `unsafe` declarations | PASS | `step` uses well-founded termination on `q.length`; all others structurally recursive |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `run_eq_longestSuffixState`, `run_longest_suffix_invariant`, `inFailChain_iff_isSuffix`, `output_chain_completeness` |
