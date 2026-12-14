# Theorem 35: Amortized Analysis — Potential Method, Binary Counter & Two-Stack Queue

## Historical Context

**Amortized analysis** evaluates the worst-case average cost per operation over an entire sequence of operations, even when individual operations may occasionally be expensive. **Robert Endre Tarjan** (1985, *"Amortized Computational Complexity"*, *SIAM Journal on Algebraic and Discrete Methods* 6(2):306–318) unified the subject by introducing the **potential method** (inspired by Daniel Sleator's physicist's analogy): a non-negative potential function $\Phi(D)$ stores "prepaid energy" in the data structure that pays for occasional costly restructurings.

Two canonical textbook applications (CLRS Chapter 16) illustrate the power of the potential method:
1. **Incrementing a binary counter:** A single increment can flip $\Theta(\log k)$ trailing `1` bits, yet over $k$ increments from zero the total number of bit flips is at most $2k$.
2. **Two-stack FIFO queue:** Implementing a functional queue with an `inbox` stack and an `outbox` stack reverses `inbox` into `outbox` when `outbox` empties (worst-case $\Theta(n)$), yet any sequence of $k$ `enqueue`/`dequeue` operations performs at most $2k$ elementary stack operations.

---

## Theorem Statement

Let $(S, \mathrm{Op}, \mathrm{step}, c, \Phi)$ be a state-transition system with actual cost $c : S \times \mathrm{Op} \to \mathbb{N}$ and non-negative potential $\Phi : S \to \mathbb{N}$. Define the amortized cost of operation $\mathrm{op}$ at state $s$ by
$$\hat{c}(s, \mathrm{op}) = c(s, \mathrm{op}) + \Phi(\mathrm{step}(s, \mathrm{op})) - \Phi(s).$$

1. **Telescoping Potential Identity (`potential_method_eq`):** For any initial state $s_0$ and sequence $\mathrm{ops} = (\mathrm{op}_1, \dots, \mathrm{op}_k)$ ending in state $s_k$,
   $$\sum_{i=1}^k c(s_{i-1}, \mathrm{op}_i) + \Phi(s_k) = \sum_{i=1}^k \hat{c}(s_{i-1}, \mathrm{op}_i) + \Phi(s_0).$$
2. **Potential Method Upper Bound (`potential_method_bound`):** If $\hat{c}(s, \mathrm{op}) \le C$ for all $(s, \mathrm{op})$, then $\sum c \le C \cdot k + \Phi(s_0)$.
3. **Binary Counter (`inc_toNat`, `inc_amortized_exact`, `binaryCounter_total_cost`):** With $\Phi(b) = \mathrm{popcount}(b)$, $\mathrm{toNat}(\mathrm{inc}(b)) = \mathrm{toNat}(b) + 1$, every increment has exact amortized cost $\hat{c} = 2$, and $k$ increments from zero flip at most $2k$ bits.
4. **Two-Stack Queue (`enqueue_toList`, `dequeue_toList_none`, `dequeue_toList_some`, `twoStackQueue_total_cost`):** Representing $\mathrm{toList}(q) = q.\mathrm{outbox} \mathbin{+\!\!+} \mathrm{reverse}(q.\mathrm{inbox})$ with $\Phi(q) = |q.\mathrm{inbox}|$, `enqueue` and `dequeue` satisfy exact FIFO semantics, every operation has amortized cost $\hat{c} \le 2$, and $k$ operations from the empty queue perform at most $2k$ stack operations.

---

## Proof Overview

- **Telescoping Identity:** Straightforward induction on `ops`; intermediate potentials $\Phi(s_1), \dots, \Phi(s_{k-1})$ cancel pairwise, and non-negativity $\Phi(s_k) \ge 0$ yields the upper bound.
- **Binary Counter:** If `inc` flips $t$ trailing `1` bits to `0` and sets one `0` bit to `1`, the actual cost is $t + 1$ while $\Delta \Phi = 1 - t$, giving $\hat{c} = (t + 1) + (1 - t) = 2$ identically.
- **Two-Stack Queue:** `enqueue` pushes onto `inbox` ($c = 1, \Delta \Phi = +1 \implies \hat{c} = 2$). `dequeue` with nonempty `outbox` pops once ($c = 1, \Delta \Phi = 0 \implies \hat{c} = 1$); with empty `outbox` and `inbox` of length $m \ge 1$, it transfers all $m$ elements and pops the front ($c = m + 1, \Delta \Phi = -m \implies \hat{c} = 1$). Applying `potential_method_bound` with $\Phi(\text{empty}) = 0$ immediately bounds $k$ operations by $2k$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Telescoping Potential Identity | `Algorithms.AmortizedPotentialMethod.potential_method_eq` |
| General Amortized Upper Bound | `Algorithms.AmortizedPotentialMethod.potential_method_bound` |
| Binary Counter Arithmetic Correctness | `Algorithms.AmortizedPotentialMethod.inc_toNat` |
| Binary Counter Exact Amortized Cost $= 2$ | `Algorithms.AmortizedPotentialMethod.inc_amortized_exact` |
| Binary Counter $2k$ Aggregate Bound | `Algorithms.AmortizedPotentialMethod.binaryCounter_total_cost` |
| Two-Stack Queue FIFO Enqueue | `Algorithms.AmortizedPotentialMethod.enqueue_toList` |
| Two-Stack Queue FIFO Dequeue | `Algorithms.AmortizedPotentialMethod.dequeue_toList_none`, `dequeue_toList_some` |
| Two-Stack Queue Amortized Cost $\le 2$ | `Algorithms.AmortizedPotentialMethod.twoStackQueue_amortized_le_two` |
| Two-Stack Queue $2k$ Aggregate Bound | `Algorithms.AmortizedPotentialMethod.twoStackQueue_total_cost` |
