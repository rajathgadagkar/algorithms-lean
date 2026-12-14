# Audit Report: Boyer–Moore Majority Vote Algorithm

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `PATH="$HOME/.elan/bin:$PATH" lean /home/antigravity/algorithms-lean/theorems/45-boyer-moore-majority-vote/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.BoyerMooreMajorityVote.boyerMoorePass_invariant' depends on axioms: [propext, Quot.sound]
'Algorithms.BoyerMooreMajorityVote.boyerMooreCandidate_of_majority' depends on axioms: [propext, Quot.sound]
'Algorithms.BoyerMooreMajorityVote.majority_unique' depends on axioms: [propext, Quot.sound]
'Algorithms.BoyerMooreMajorityVote.boyerMooreMajority_iff' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Quot.sound]` |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `boyerMoorePass_invariant`, `boyerMooreCandidate_of_majority`, `majority_unique`, `boyerMooreMajority_iff` |
