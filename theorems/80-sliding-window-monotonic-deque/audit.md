# Verification Audit — Sliding Window Maximum via Monotonic Deque

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source File:** `theorems/80-sliding-window-monotonic-deque/Theorem.lean`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`

## Axiom Check Output

```text
'Algorithms.SlidingWindowMonotonicDeque.dequeInv_step_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.SlidingWindowMonotonicDeque.runDeque_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.SlidingWindowMonotonicDeque.runDeque_front_eq_windowMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.SlidingWindowMonotonicDeque.runDeque_ops_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.SlidingWindowMonotonicDeque.runDeque_ops_le_two_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status |
|---|---|
| Zero `sorry` / `sorryAx` | Passed |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Passed |
| Zero custom `axiom` declarations | Passed |
| Zero external dependencies (no Mathlib) | Passed |
| Zero compiler warnings | Passed |
| Termination formally verified | Passed |
