# Audit Report — Theorem 31: Binary Min-Heap & Heapsort Correctness

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **External Dependencies:** None (pure Lean 4 core)
- **Compilation Status:** Passed with exit code 0, zero warnings, zero `sorry`
- **Verification Command:**
  ```bash
  PATH="$HOME/.elan/bin:$PATH" lean /home/antigravity/algorithms-lean/theorems/31-binary-heap-heapsort/Theorem.lean
  ```

## Axiom Audit (`#print axioms`)

```text
'Algorithms.BinaryHeapHeapsort.merge_isHeap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BinaryHeapHeapsort.merge_count' depends on axioms: [propext, Quot.sound]
'Algorithms.BinaryHeapHeapsort.insert_isHeap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BinaryHeapHeapsort.insert_count' depends on axioms: [propext, Quot.sound]
'Algorithms.BinaryHeapHeapsort.findMin_spec' depends on axioms: [propext]
'Algorithms.BinaryHeapHeapsort.deleteMin_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BinaryHeapHeapsort.heapSort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Algorithms.BinaryHeapHeapsort.heapSort_count' depends on axioms: [propext, Quot.sound]
```

## Integrity Checklist

| Check | Status |
|---|---|
| Zero `sorry` / `sorryAx` | Pass |
| Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` | Pass |
| Zero custom `axiom` declarations | Pass |
| Zero external dependencies (no Mathlib) | Pass |
| Zero compiler warnings | Pass |
| Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`) | Pass |
