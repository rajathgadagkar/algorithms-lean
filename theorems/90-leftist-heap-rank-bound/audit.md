# Audit Report: Leftist Heap (Rank Property & $O(\log n)$ Right-Spine Merge Bound)

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:** `lean theorems/90-leftist-heap-rank-bound/Theorem.lean`

## Axiom Verification (`#print axioms`)

```text
'Algorithms.LeftistHeap.leftist_rank_bound' depends on axioms: [propext, Quot.sound]
'Algorithms.LeftistHeap.merge_isLeftist' depends on axioms: [propext, Quot.sound]
'Algorithms.LeftistHeap.merge_isHeap' depends on axioms: [propext, Quot.sound]
'Algorithms.LeftistHeap.merge_count' depends on axioms: [propext, Quot.sound]
'Algorithms.LeftistHeap.mergeSteps_le_rank_add' depends on axioms: [propext, Quot.sound]
'Algorithms.LeftistHeap.mergeSteps_exp_bound' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Pure Lean 4 core (no Mathlib / external imports) | PASS | Zero `import` statements |
| Zero `sorry` / `sorryAx` | PASS | Verified via `#print axioms` |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | PASS | Verified via `#print axioms` |
| Zero custom `axiom` declarations | PASS | Only standard Lean axioms `[propext, Quot.sound]` |
| Zero `partial` / `unsafe` declarations | PASS | `merge` and `mergeSteps` terminate on `size t₁ + size t₂`; all others structurally recursive |
| Zero compiler warnings | PASS | Clean exit code 0 |
| All main theorems verified | PASS | `leftist_rank_bound`, `merge_isLeftist`, `merge_isHeap`, `merge_count`, `mergeSteps_le_rank_add`, `mergeSteps_exp_bound` |
