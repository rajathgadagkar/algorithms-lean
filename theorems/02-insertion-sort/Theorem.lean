/-!
# Insertion Sort: Total Correctness, Permutation, and Stability

Formalization of keyed insertion sort on polymorphic lists `List α` with an
arbitrary key projection `key : α → Nat`.

We prove:
1. **Sortedness** (`insertionSort_sorted`): the output list is non-decreasing
   with respect to `key`.
2. **Permutation** (`insertionSort_perm`, `insertionSort_count`): the output is
   a permutation of the input (preserving every element's multiplicity).
3. **Stability** (`insertionSort_stable`): for every key value `k`, filtering
   the sorted list for elements with `key x = k` yields the exact same sequence
   as filtering the input list—equal-key elements preserve their original
   relative order.
-/

namespace Algorithms.InsertionSort

/-- A list is sorted with respect to `key : α → Nat` when adjacent elements are
non-decreasing in key order. -/
inductive SortedBy {α : Type} (key : α → Nat) : List α → Prop where
  | nil : SortedBy key []
  | single (x : α) : SortedBy key [x]
  | cons {x y : α} {ys : List α} :
      key x ≤ key y → SortedBy key (y :: ys) → SortedBy key (x :: y :: ys)

/-- Inductive permutation relation on lists (no `DecidableEq` required). -/
inductive Perm {α : Type} : List α → List α → Prop where
  | nil : Perm [] []
  | cons (x : α) {l₁ l₂ : List α} : Perm l₁ l₂ → Perm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : Perm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

theorem Perm.refl {α : Type} : ∀ (l : List α), Perm l l
  | [] => .nil
  | x :: xs => .cons x (Perm.refl xs)

theorem Perm.symm {α : Type} {l₁ l₂ : List α} (h : Perm l₁ l₂) : Perm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem Perm.length_eq {α : Type} {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multiplicity of an element in a list (for types with decidable equality). -/
def count {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + count a xs

theorem Perm.count_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h : Perm l₁ l₂) (a : α) : count a l₁ = count a l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [count, ih]
  | swap x y l =>
    simp only [count]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Insert `x` into a list `xs` at the first position where `key x ≤ key y`.
Using `≤` (rather than `<`) is what guarantees stability. -/
def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

/-- Insertion sort with respect to `key : α → Nat`. -/
def insertionSort {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (insertionSort key xs)

/-- `insertBy` preserves `SortedBy`. -/
theorem insertBy_sorted {α : Type} (key : α → Nat) (x : α) :
    ∀ {xs : List α}, SortedBy key xs → SortedBy key (insertBy key x xs)
  | [], _ => .single x
  | [y], _ => by
    unfold insertBy
    split
    · rename_i hle
      exact .cons hle (.single y)
    · rename_i hgt
      exact .cons (by omega) (.single x)
  | y :: z :: zs, .cons hyz hzs => by
    unfold insertBy
    split
    · rename_i hxy
      exact .cons hxy (.cons hyz hzs)
    · rename_i hnot_xy
      have hrec := insertBy_sorted key x hzs
      unfold insertBy at hrec ⊢
      by_cases hxz : key x ≤ key z
      · simp only [hxz, ↓reduceIte] at hrec ⊢
        exact .cons (by omega) hrec
      · simp only [hxz, ↓reduceIte] at hrec ⊢
        exact .cons hyz hrec

/-- **Sortedness**: `insertionSort key xs` is always sorted by `key`. -/
theorem insertionSort_sorted {α : Type} (key : α → Nat) :
    ∀ (xs : List α), SortedBy key (insertionSort key xs)
  | [] => .nil
  | x :: xs => insertBy_sorted key x (insertionSort_sorted key xs)

/-- `insertBy key x xs` is a permutation of `x :: xs`. -/
theorem insertBy_perm {α : Type} (key : α → Nat) (x : α) :
    ∀ (xs : List α), Perm (x :: xs) (insertBy key x xs)
  | [] => Perm.refl [x]
  | y :: ys => by
    unfold insertBy
    split
    · exact Perm.refl (x :: y :: ys)
    · exact Perm.trans (Perm.swap y x ys) (Perm.cons y (insertBy_perm key x ys))

/-- **Permutation**: `insertionSort key xs` is a permutation of `xs`. -/
theorem insertionSort_perm {α : Type} (key : α → Nat) :
    ∀ (xs : List α), Perm xs (insertionSort key xs)
  | [] => .nil
  | x :: xs =>
    Perm.trans (Perm.cons x (insertionSort_perm key xs))
      (insertBy_perm key x (insertionSort key xs))

/-- **Multiplicity preservation**: every element occurs the same number of times
before and after sorting. -/
theorem insertionSort_count {α : Type} [DecidableEq α] (key : α → Nat)
    (xs : List α) (a : α) :
    count a (insertionSort key xs) = count a xs :=
  (insertionSort_perm key xs).symm.count_eq a

/-- **Length preservation**: sorting preserves list length. -/
theorem insertionSort_length {α : Type} (key : α → Nat) (xs : List α) :
    (insertionSort key xs).length = xs.length :=
  (insertionSort_perm key xs).symm.length_eq

/-- Key lemma for stability: inserting `x` via `insertBy` commutes with filtering
for any key `k`—if `key x = k`, `x` is placed strictly before all existing
elements with key `k`. -/
theorem filter_insertBy {α : Type} (key : α → Nat) (k : Nat) (x : α) :
    ∀ (xs : List α),
      (insertBy key x xs).filter (fun z => key z == k) =
      (x :: xs).filter (fun z => key z == k)
  | [] => rfl
  | y :: ys => by
    unfold insertBy
    split
    · rfl
    · rename_i hnot_le
      have hlt : key y < key x := by omega
      have ih := filter_insertBy key k x ys
      by_cases hyk : key y == k
      · have hxk : (key x == k) = false := by
          have hyk' : key y = k := beq_iff_eq.mp hyk
          exact beq_false_of_ne (by omega)
        simp only [List.filter, hyk, hxk] at ih ⊢
        rw [ih]
      · have hyk_false : (key y == k) = false := Bool.eq_false_iff.mpr hyk
        cases hxk : (key x == k) <;> simp only [List.filter, hyk_false, hxk] at ih ⊢ <;> exact ih

/-- **Stability**: for every key `k`, the subsequence of elements having key `k`
is identical before and after `insertionSort`. -/
theorem insertionSort_stable {α : Type} (key : α → Nat) (xs : List α) (k : Nat) :
    (insertionSort key xs).filter (fun z => key z == k) =
    xs.filter (fun z => key z == k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (insertBy key x (insertionSort key xs)).filter (fun z => key z == k) =
      (x :: xs).filter (fun z => key z == k)
    rw [filter_insertBy]
    cases hxk : (key x == k) <;> simp [List.filter, hxk, ih]

#print axioms insertionSort_sorted
#print axioms insertionSort_perm
#print axioms insertionSort_count
#print axioms insertionSort_length
#print axioms insertionSort_stable

end Algorithms.InsertionSort
