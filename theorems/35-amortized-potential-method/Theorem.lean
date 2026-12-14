/-!
# Theorem 35: Amortized Analysis — Potential Method, Binary Counter & Two-Stack Queue

This file formalizes Tarjan's potential method for amortized analysis (Tarjan 1985)
together with two canonical data-structure applications:
1. **General Potential Method (`potential_method_eq`, `potential_method_bound`):**
   For any state transition system with non-negative potential `Φ : S → Nat`,
   the telescoping identity
     `∑ actualCost + Φ(s_k) = ∑ amortizedCost + Φ(s_0)`
   implies that whenever `Φ(s_0) = 0` and each operation has amortized cost `≤ C`,
   any sequence of `k` operations incurs total actual cost `≤ C * k`.
2. **Binary Counter (`inc_toNat`, `inc_amortized_exact`, `binaryCounter_total_cost`):**
   Incrementing a least-significant-bit-first binary counter has exact arithmetic
   semantics `toNat (inc bs) = toNat bs + 1` and exact amortized cost `2` under
   potential `Φ = popcount`, so `k` increments from zero flip at most `2 * k` bits.
3. **Two-Stack Amortized Queue (`enqueue_toList`, `dequeue_toList`, `twoStackQueue_total_cost`):**
   A functional queue implemented with an inbox stack and an outbox stack preserves
   exact FIFO semantics and incurs amortized cost `≤ 2` per operation under potential
   `Φ = inbox.length`, so `k` queue operations from empty perform at most `2 * k`
   elementary stack operations.

Zero external dependencies; verified in pure Lean 4.
-/

namespace Algorithms.AmortizedPotentialMethod

/-! ### Part 1: General Potential Method (Tarjan 1985) -/

/-- A state-transition system equipped with an actual cost function and
    a non-negative potential function `Φ : S → Nat`. -/
structure PotentialSystem (S Op : Type) where
  step : S → Op → S
  actualCost : S → Op → Nat
  phi : S → Nat

/-- Execute a sequence of operations from initial state `s`. -/
def PotentialSystem.run {S Op : Type} (sys : PotentialSystem S Op) : S → List Op → S
  | s, [] => s
  | s, op :: ops => sys.run (sys.step s op) ops

/-- Total actual cost incurred by executing `ops` from state `s`. -/
def PotentialSystem.totalActual {S Op : Type} (sys : PotentialSystem S Op) : S → List Op → Nat
  | _, [] => 0
  | s, op :: ops => sys.actualCost s op + sys.totalActual (sys.step s op) ops

/-- Amortized cost of a single operation `op` from state `s`:
    `ĉ = c + Φ(s') - Φ(s)`. -/
def PotentialSystem.amortizedCost {S Op : Type} (sys : PotentialSystem S Op) (s : S) (op : Op) : Int :=
  (sys.actualCost s op : Int) + (sys.phi (sys.step s op) : Int) - (sys.phi s : Int)

/-- Total amortized cost over a sequence of operations `ops` from state `s`. -/
def PotentialSystem.totalAmortized {S Op : Type} (sys : PotentialSystem S Op) : S → List Op → Int
  | _, [] => 0
  | s, op :: ops => sys.amortizedCost s op + sys.totalAmortized (sys.step s op) ops

/-- **Telescoping Potential Identity (Tarjan 1985):**
    `totalActual s ops + Φ(run s ops) = totalAmortized s ops + Φ(s)`. -/
theorem potential_method_eq {S Op : Type} (sys : PotentialSystem S Op) (s : S) (ops : List Op) :
    (sys.totalActual s ops : Int) + (sys.phi (sys.run s ops) : Int) =
      sys.totalAmortized s ops + (sys.phi s : Int) := by
  induction ops generalizing s with
  | nil =>
    simp [PotentialSystem.totalActual, PotentialSystem.run, PotentialSystem.totalAmortized]
  | cons op ops ih =>
    simp only [PotentialSystem.totalActual, PotentialSystem.run, PotentialSystem.totalAmortized,
      PotentialSystem.amortizedCost]
    have h := ih (sys.step s op)
    omega

/-- **General Potential Method Upper Bound:**
    If every operation has amortized cost at most `C` (an integer bound `C : Nat`),
    then `totalActual s ops ≤ C * ops.length + Φ(s)`.
    In particular, when `Φ(s) = 0`, `totalActual s ops ≤ C * ops.length`. -/
theorem potential_method_bound {S Op : Type} (sys : PotentialSystem S Op)
    (C : Nat) (hbound : ∀ s op, sys.amortizedCost s op ≤ (C : Int))
    (s : S) (ops : List Op) :
    sys.totalActual s ops ≤ C * ops.length + sys.phi s := by
  have hsum : sys.totalAmortized s ops ≤ (C : Int) * (ops.length : Int) := by
    induction ops generalizing s with
    | nil =>
      simp [PotentialSystem.totalAmortized]
    | cons op ops ih =>
      simp only [PotentialSystem.totalAmortized, List.length_cons]
      have h1 := hbound s op
      have h2 := ih (sys.step s op)
      have hmul : (C : Int) * ((ops.length + 1 : Nat) : Int) =
          (C : Int) + (C : Int) * (ops.length : Int) := by
        grind
      omega
  have htel := potential_method_eq sys s ops
  have hphi_nonneg : (0 : Int) ≤ (sys.phi (sys.run s ops) : Int) := Int.natCast_nonneg _
  have hle : (sys.totalActual s ops : Int) ≤ (C : Int) * (ops.length : Int) + (sys.phi s : Int) := by
    omega
  omega

/-! ### Part 2: Binary Counter -/

/-- Value of a little-endian (LSB-first) binary counter. -/
def toNat : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * toNat bs
  | true :: bs => 1 + 2 * toNat bs

/-- Increment a little-endian binary counter by 1. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: inc bs

/-- Actual bit-flip cost of `inc`: flips all trailing `true` bits and the first `false`/new bit. -/
def incCost : List Bool → Nat
  | [] => 1
  | false :: _ => 1
  | true :: bs => 1 + incCost bs

/-- Number of `true` (1) bits in the counter (the potential function `Φ`). -/
def popcount : List Bool → Nat
  | [] => 0
  | false :: bs => popcount bs
  | true :: bs => 1 + popcount bs

/-- Arithmetic correctness of binary increment: `toNat (inc bs) = toNat bs + 1`. -/
theorem inc_toNat (bs : List Bool) : toNat (inc bs) = toNat bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [inc, toNat]; omega
    | true => simp [inc, toNat, ih]; omega

/-- **Exact Single-Step Amortized Cost of Binary Increment:**
    `incCost bs + popcount (inc bs) = popcount bs + 2`. -/
theorem inc_amortized_exact (bs : List Bool) :
    incCost bs + popcount (inc bs) = popcount bs + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [inc, incCost, popcount]; omega
    | true => simp [inc, incCost, popcount]; omega

/-- Potential system for the binary counter (unit operation = `inc`). -/
def binaryCounterSystem : PotentialSystem (List Bool) Unit where
  step := fun bs _ => inc bs
  actualCost := fun bs _ => incCost bs
  phi := popcount

theorem binaryCounter_amortized_eq_two (bs : List Bool) (u : Unit) :
    binaryCounterSystem.amortizedCost bs u = 2 := by
  simp only [binaryCounterSystem, PotentialSystem.amortizedCost]
  have h := inc_amortized_exact bs
  omega

/-- **Binary Counter Aggregate Bound:**
    Starting from an empty (zero) counter, any `k` increments flip at most `2 * k` bits. -/
theorem binaryCounter_total_cost (k : Nat) :
    binaryCounterSystem.totalActual [] (List.replicate k ()) ≤ 2 * k := by
  have h := potential_method_bound binaryCounterSystem 2
    (fun s op => by rw [binaryCounter_amortized_eq_two s op]; omega)
    [] (List.replicate k ())
  simpa [binaryCounterSystem, popcount, List.length_replicate] using h

/-! ### Part 3: Two-Stack Amortized Queue -/

/-- Functional FIFO queue backed by two stacks (`inbox` for pushes, `outbox` for pops). -/
structure TwoStackQueue (α : Type) where
  inbox : List α
  outbox : List α

/-- Empty two-stack queue. -/
def TwoStackQueue.empty {α : Type} : TwoStackQueue α := ⟨[], []⟩

/-- Logical FIFO sequence represented by the queue (front = head of list). -/
def TwoStackQueue.toList {α : Type} (q : TwoStackQueue α) : List α :=
  q.outbox ++ q.inbox.reverse

/-- Queue operations. -/
inductive QueueOp (α : Type) where
  | enqueue (x : α)
  | dequeue

/-- Execute one queue operation, returning the next queue state. -/
def TwoStackQueue.step {α : Type} (q : TwoStackQueue α) : QueueOp α → TwoStackQueue α
  | .enqueue x => ⟨x :: q.inbox, q.outbox⟩
  | .dequeue =>
    match q.outbox with
    | _ :: ys => ⟨q.inbox, ys⟩
    | [] =>
      match q.inbox.reverse with
      | [] => ⟨[], []⟩
      | _ :: ys => ⟨[], ys⟩

/-- Dequeue output value (front element if nonempty). -/
def TwoStackQueue.dequeueVal {α : Type} (q : TwoStackQueue α) : Option α :=
  match q.outbox with
  | y :: _ => some y
  | [] =>
    match q.inbox.reverse with
    | [] => none
    | y :: _ => some y

/-- Actual elementary stack-operation cost of each queue operation:
    - `enqueue`: 1 push to `inbox`.
    - `dequeue` with nonempty `outbox`: 1 pop from `outbox`.
    - `dequeue` with empty `outbox` and empty `inbox`: 0 stack ops.
    - `dequeue` with empty `outbox` and nonempty `inbox`: `inbox.length` transfers + 1 pop. -/
def TwoStackQueue.opCost {α : Type} (q : TwoStackQueue α) : QueueOp α → Nat
  | .enqueue _ => 1
  | .dequeue =>
    match q.outbox with
    | _ :: _ => 1
    | [] =>
      match q.inbox with
      | [] => 0
      | _ :: _ => q.inbox.length + 1

/-- **FIFO Semantics of Enqueue:**
    Appends `x` to the back of the logical queue. -/
theorem enqueue_toList {α : Type} (q : TwoStackQueue α) (x : α) :
    (q.step (.enqueue x)).toList = q.toList ++ [x] := by
  simp [TwoStackQueue.step, TwoStackQueue.toList, List.reverse_cons, List.append_assoc]

/-- **FIFO Semantics of Dequeue (Empty Case):**
    Dequeue returns `none` iff the logical queue is empty, and leaves it empty. -/
theorem dequeue_toList_none {α : Type} (q : TwoStackQueue α) :
    q.dequeueVal = none ↔ q.toList = [] := by
  cases hOut : q.outbox with
  | nil =>
    cases hRev : q.inbox.reverse with
    | nil =>
      simp [TwoStackQueue.dequeueVal, TwoStackQueue.toList, hOut, hRev]
    | cons y ys =>
      simp [TwoStackQueue.dequeueVal, TwoStackQueue.toList, hOut, hRev]
  | cons y ys =>
    simp [TwoStackQueue.dequeueVal, TwoStackQueue.toList, hOut]

/-- **FIFO Semantics of Dequeue (Nonempty Case):**
    Whenever dequeue returns `some y`, `y` is the exact front of `q.toList` and
    the updated queue's logical sequence is the exact tail. -/
theorem dequeue_toList_some {α : Type} (q : TwoStackQueue α) (y : α)
    (h : q.dequeueVal = some y) :
    q.toList = y :: (q.step .dequeue).toList := by
  cases hOut : q.outbox with
  | nil =>
    cases hRev : q.inbox.reverse with
    | nil =>
      simp [TwoStackQueue.dequeueVal, hOut, hRev] at h
    | cons z zs =>
      simp [TwoStackQueue.dequeueVal, hOut, hRev] at h
      subst h
      simp [TwoStackQueue.toList, TwoStackQueue.step, hOut, hRev]
  | cons z zs =>
    simp [TwoStackQueue.dequeueVal, hOut] at h
    subst h
    simp [TwoStackQueue.toList, TwoStackQueue.step, hOut]

/-- Potential system for the two-stack queue with `Φ(q) = q.inbox.length`. -/
def twoStackQueueSystem (α : Type) : PotentialSystem (TwoStackQueue α) (QueueOp α) where
  step := TwoStackQueue.step
  actualCost := TwoStackQueue.opCost
  phi := fun q => q.inbox.length

/-- **O(1) Amortized Cost per Queue Operation:**
    Every `enqueue` has amortized cost `2` and every `dequeue` has amortized cost `≤ 1`. -/
theorem twoStackQueue_amortized_le_two {α : Type} (q : TwoStackQueue α) (op : QueueOp α) :
    (twoStackQueueSystem α).amortizedCost q op ≤ 2 := by
  cases op with
  | enqueue x =>
    simp only [twoStackQueueSystem, PotentialSystem.amortizedCost, TwoStackQueue.step,
      TwoStackQueue.opCost, List.length_cons]
    omega
  | dequeue =>
    simp only [twoStackQueueSystem, PotentialSystem.amortizedCost, TwoStackQueue.step,
      TwoStackQueue.opCost]
    cases hOut : q.outbox with
    | cons y ys =>
      simp only []
      omega
    | nil =>
      cases hIn : q.inbox with
      | nil =>
        simp only [List.reverse_nil, List.length_nil]
        omega
      | cons z zs =>
        cases hRev : (z :: zs).reverse with
        | nil =>
          have hlen : (z :: zs).reverse.length = 0 := by rw [hRev]; rfl
          simp at hlen
        | cons w ws =>
          simp only [List.length_nil, List.length_cons]
          omega

/-- **Two-Stack Queue Aggregate Bound:**
    Starting from an empty queue, any sequence of `k` queue operations (`enqueue`/`dequeue`)
    performs at most `2 * k` elementary stack operations in total. -/
theorem twoStackQueue_total_cost {α : Type} (ops : List (QueueOp α)) :
    (twoStackQueueSystem α).totalActual TwoStackQueue.empty ops ≤ 2 * ops.length := by
  have h := potential_method_bound (twoStackQueueSystem α) 2
    twoStackQueue_amortized_le_two TwoStackQueue.empty ops
  simpa [twoStackQueueSystem, TwoStackQueue.empty] using h

end Algorithms.AmortizedPotentialMethod

#print axioms Algorithms.AmortizedPotentialMethod.potential_method_eq
#print axioms Algorithms.AmortizedPotentialMethod.potential_method_bound
#print axioms Algorithms.AmortizedPotentialMethod.inc_toNat
#print axioms Algorithms.AmortizedPotentialMethod.inc_amortized_exact
#print axioms Algorithms.AmortizedPotentialMethod.binaryCounter_total_cost
#print axioms Algorithms.AmortizedPotentialMethod.enqueue_toList
#print axioms Algorithms.AmortizedPotentialMethod.dequeue_toList_none
#print axioms Algorithms.AmortizedPotentialMethod.dequeue_toList_some
#print axioms Algorithms.AmortizedPotentialMethod.twoStackQueue_amortized_le_two
#print axioms Algorithms.AmortizedPotentialMethod.twoStackQueue_total_cost
