# Audit Report: Longest Increasing Subsequence, Patience Sorting & Erdős–Szekeres

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `PATH="$HOME/.elan/bin:$PATH" lean /home/antigravity/algorithms-lean/theorems/41-longest-increasing-subsequence/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.LongestIncreasingSubsequence.weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.LongestIncreasingSubsequence.patiencePiles_isNonIncDecomp' depends on axioms: [propext, Quot.sound]
'Algorithms.LongestIncreasingSubsequence.patienceLIS_exact' depends on axioms: [propext, Quot.sound]
'Algorithms.LongestIncreasingSubsequence.patienceLIS_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.LongestIncreasingSubsequence.erdos_szekeres' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `weak_duality`, `patiencePiles_isNonIncDecomp`, `patienceLIS_exact`, `patienceLIS_optimal`, `erdos_szekeres` |
