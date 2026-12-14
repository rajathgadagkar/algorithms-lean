# Verification Audit — Theorem 35: Amortized Analysis (Potential Method, Binary Counter & Two-Stack Queue)

- **File:** `theorems/35-amortized-potential-method/Theorem.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code `0`, zero warnings, zero `sorry`.

## Axiom Audit (`#print axioms`)

```text
'Algorithms.AmortizedPotentialMethod.potential_method_eq' depends on axioms: [propext, Quot.sound]
'Algorithms.AmortizedPotentialMethod.potential_method_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.AmortizedPotentialMethod.inc_toNat' depends on axioms: [propext, Quot.sound]
'Algorithms.AmortizedPotentialMethod.inc_amortized_exact' depends on axioms: [propext, Quot.sound]
'Algorithms.AmortizedPotentialMethod.binaryCounter_total_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Algorithms.AmortizedPotentialMethod.enqueue_toList' depends on axioms: [propext]
'Algorithms.AmortizedPotentialMethod.dequeue_toList_none' depends on axioms: [propext]
'Algorithms.AmortizedPotentialMethod.dequeue_toList_some' depends on axioms: [propext]
'Algorithms.AmortizedPotentialMethod.twoStackQueue_amortized_le_two' depends on axioms: [propext, Quot.sound]
'Algorithms.AmortizedPotentialMethod.twoStackQueue_total_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Integrity Checklist

| Check | Status | Notes |
|---|---|---|
| Zero `sorry` / `sorryAx` | Pass | Verified by Lean compiler and `#print axioms`. |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass | Pure kernel proofs only. |
| Zero custom `axiom` declarations | Pass | Completely self-contained in pure Lean 4. |
| Faithful definitions | Pass | Exact abstract `PotentialSystem`, LSB-first binary counter with `popcount` potential, and two-stack functional FIFO queue with `inbox.length` potential. |
