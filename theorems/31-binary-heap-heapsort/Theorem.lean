/-
  Theorem 31: Binary Min-Heap & Heapsort Correctness
  (Williams 1964, Floyd 1964)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.BinaryHeapHeapsort

/-- Binary min-heap storing natural-number keys. -/
inductive Heap where
  | empty : Heap
  | node : Nat → Heap → Heap → Heap

/-- Number of elements stored in a heap. -/
def size : Heap → Nat
  | .empty => 0
  | .node _ l r => 1 + size l + size r

/-- Structural membership predicate for a heap. -/
def mem (x : Nat) : Heap → Prop
  | .empty => False
  | .node v l r => x = v ∨ mem x l ∨ mem x r

/-- Multiplicity (element count) of `x` in a heap. -/
def count (x : Nat) : Heap → Nat
  | .empty => 0
  | .node v l r => (if x = v then 1 else 0) + count x l + count x r

/-- Min-heap ordering invariant: every node's key is `≤` all keys in its subtrees,
    and both subtrees recursively satisfy `IsHeap`. -/
def IsHeap : Heap → Prop
  | .empty => True
  | .node v l r =>
      (∀ y, mem y l → v ≤ y) ∧
      (∀ y, mem y r → v ≤ y) ∧
      IsHeap l ∧ IsHeap r

/-- Multiplicity of `x` in a list. -/
def listCount (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x = y then 1 else 0) + listCount x ys

/-- Non-decreasing sortedness predicate for lists. -/
def Sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ Sorted (b :: rest)

/-- Merges two binary min-heaps (skew-heap / binary-heap meld). -/
def merge : Heap → Heap → Heap
  | .empty, h2 => h2
  | h1, .empty => h1
  | .node v1 l1 r1, .node v2 l2 r2 =>
      if v1 ≤ v2 then
        .node v1 r1 (merge l1 (.node v2 l2 r2))
      else
        .node v2 r2 (merge (.node v1 l1 r1) l2)
termination_by h1 h2 => size h1 + size h2
decreasing_by
  · simp only [size]; omega
  · simp only [size]; omega

/-- Inserts a single element into a binary min-heap. -/
def insert (x : Nat) (h : Heap) : Heap :=
  merge (.node x .empty .empty) h

/-- Returns the minimum element of a heap, if non-empty. -/
def findMin : Heap → Option Nat
  | .empty => none
  | .node v _ _ => some v

/-- Removes and returns the minimum element of a heap along with the remaining heap. -/
def deleteMin : Heap → Option (Nat × Heap)
  | .empty => none
  | .node v l r => some (v, merge l r)

/-- Builds a binary min-heap from a list of elements. -/
def fromList : List Nat → Heap
  | [] => .empty
  | x :: xs => insert x (fromList xs)

/-! ### Part 1: Basic Structural Lemmas -/

/-- `mem x h` holds iff `count x h > 0`. -/
theorem mem_iff_count_pos (x : Nat) (h : Heap) : mem x h ↔ 0 < count x h := by
  induction h with
  | empty => simp [mem, count]
  | node v l r ihl ihr =>
    simp only [mem, count]
    by_cases hxv : x = v
    · subst hxv; simp; omega
    · simp only [hxv, ↓reduceIte, Nat.zero_add, false_or]
      rw [ihl, ihr]
      omega

/-- `merge` preserves total heap size. -/
theorem size_merge (h1 h2 : Heap) : size (merge h1 h2) = size h1 + size h2 := by
  fun_induction merge h1 h2 with
  | case1 h2 => simp [size]
  | case2 h1 => simp [size]
  | case3 v1 l1 r1 v2 l2 r2 hle ih =>
    simp only [size] at ih ⊢
    omega
  | case4 v1 l1 r1 v2 l2 r2 hgt ih =>
    simp only [size] at ih ⊢
    omega

/-- `merge` preserves element multiplicities. -/
theorem merge_count (x : Nat) (h1 h2 : Heap) :
    count x (merge h1 h2) = count x h1 + count x h2 := by
  fun_induction merge h1 h2 with
  | case1 h2 => simp [count]
  | case2 h1 => simp [count]
  | case3 v1 l1 r1 v2 l2 r2 hle ih =>
    simp only [count] at ih ⊢
    omega
  | case4 v1 l1 r1 v2 l2 r2 hgt ih =>
    simp only [count] at ih ⊢
    omega

/-- Membership in `merge h1 h2` is the union of memberships in `h1` and `h2`. -/
theorem mem_merge (x : Nat) (h1 h2 : Heap) :
    mem x (merge h1 h2) ↔ mem x h1 ∨ mem x h2 := by
  rw [mem_iff_count_pos, mem_iff_count_pos, mem_iff_count_pos, merge_count]
  omega

/-! ### Part 2: Heap Invariant Preservation -/

/-- **Theorem 1 (`merge` Preserves `IsHeap`):** Merging two valid min-heaps yields a valid min-heap. -/
theorem merge_isHeap {h1 h2 : Heap} (hh1 : IsHeap h1) (hh2 : IsHeap h2) :
    IsHeap (merge h1 h2) := by
  fun_induction merge h1 h2 with
  | case1 h2 => exact hh2
  | case2 h1 => exact hh1
  | case3 v1 l1 r1 v2 l2 r2 hle ih =>
    rcases hh1 with ⟨hl1, hr1, hih1, hih2⟩
    rcases hh2 with ⟨hl2, hr2, hih3, hih4⟩
    refine ⟨hr1, ?_, hih2, ih hih1 ⟨hl2, hr2, hih3, hih4⟩⟩
    intro y hy
    rw [mem_merge] at hy
    rcases hy with hy1 | hy2
    · exact hl1 y hy1
    · simp only [mem] at hy2
      rcases hy2 with rfl | hyl2 | hyr2
      · exact hle
      · exact Nat.le_trans hle (hl2 y hyl2)
      · exact Nat.le_trans hle (hr2 y hyr2)
  | case4 v1 l1 r1 v2 l2 r2 hgt ih =>
    rcases hh1 with ⟨hl1, hr1, hih1, hih2⟩
    rcases hh2 with ⟨hl2, hr2, hih3, hih4⟩
    have hle : v2 ≤ v1 := by omega
    refine ⟨hr2, ?_, hih4, ih ⟨hl1, hr1, hih1, hih2⟩ hih3⟩
    intro y hy
    rw [mem_merge] at hy
    rcases hy with hy1 | hy2
    · simp only [mem] at hy1
      rcases hy1 with rfl | hyl1 | hyr1
      · exact hle
      · exact Nat.le_trans hle (hl1 y hyl1)
      · exact Nat.le_trans hle (hr1 y hyr1)
    · exact hl2 y hy2

/-- **Theorem 2 (`insert` Correctness):** `insert` preserves `IsHeap` and increments the count of `x` by 1. -/
theorem insert_count (x y : Nat) (h : Heap) :
    count y (insert x h) = (if y = x then 1 else 0) + count y h := by
  simp only [insert, merge_count, count]
  omega

theorem insert_isHeap {h : Heap} (hh : IsHeap h) (x : Nat) :
    IsHeap (insert x h) := by
  apply merge_isHeap _ hh
  simp [IsHeap, mem]

/-- **Theorem 3 (`findMin` Correctness):** On a valid min-heap, `findMin` returns `none` iff the heap
    is empty, and returns `some m` where `m` is in the heap and `m ≤ y` for every element `y` in the heap. -/
theorem findMin_none_iff (h : Heap) : findMin h = none ↔ h = .empty := by
  cases h <;> simp [findMin]

theorem findMin_spec {h : Heap} (hh : IsHeap h) {m : Nat} (hm : findMin h = some m) :
    mem m h ∧ ∀ y, mem y h → m ≤ y := by
  cases h with
  | empty => simp [findMin] at hm
  | node v l r =>
    simp only [findMin, Option.some.injEq] at hm
    subst hm
    rcases hh with ⟨hl, hr, _, _⟩
    refine ⟨Or.inl rfl, ?_⟩
    intro y hy
    rcases hy with rfl | hyl | hyr
    · exact Nat.le_refl _
    · exact hl y hyl
    · exact hr y hyr

/-- **Theorem 4 (`deleteMin` Correctness):** On a valid min-heap, `deleteMin` removes the exact
    minimum element, preserves `IsHeap`, decrements `m`'s count by 1, and leaves all other counts unchanged. -/
theorem deleteMin_spec {h : Heap} (hh : IsHeap h) {m : Nat} {h' : Heap}
    (hdel : deleteMin h = some (m, h')) :
    IsHeap h' ∧
    (∀ y, mem y h → m ≤ y) ∧
    (∀ y, count y h = (if y = m then 1 else 0) + count y h') ∧
    size h' + 1 = size h := by
  cases h with
  | empty => simp [deleteMin] at hdel
  | node v l r =>
    simp only [deleteMin, Option.some.injEq, Prod.mk.injEq] at hdel
    rcases hdel with ⟨rfl, rfl⟩
    rcases hh with ⟨hl, hr, hihl, hihr⟩
    refine ⟨merge_isHeap hihl hihr, ?_, ?_, ?_⟩
    · intro y hy
      rcases hy with rfl | hyl | hyr
      · exact Nat.le_refl _
      · exact hl y hyl
      · exact hr y hyr
    · intro y
      simp only [count, merge_count]
      omega
    · simp only [size, size_merge]
      omega

/-! ### Part 3: Heapsort Correctness -/

/-- Extracts all elements from a heap in non-decreasing order by repeated `deleteMin`. -/
def toSortedList (h : Heap) : List Nat :=
  match h with
  | .empty => []
  | .node v l r => v :: toSortedList (merge l r)
termination_by size h
decreasing_by
  simp only [size_merge, size]
  omega

/-- Heapsort: build a binary min-heap from `xs`, then repeatedly extract the minimum. -/
def heapSort (xs : List Nat) : List Nat :=
  toSortedList (fromList xs)

/-- `fromList` builds a valid min-heap. -/
theorem fromList_isHeap (xs : List Nat) : IsHeap (fromList xs) := by
  induction xs with
  | nil => simp [fromList, IsHeap]
  | cons x xs ih =>
    simp only [fromList]
    exact insert_isHeap ih x

/-- `fromList` preserves element multiplicities. -/
theorem fromList_count (x : Nat) (xs : List Nat) :
    count x (fromList xs) = listCount x xs := by
  induction xs with
  | nil => simp [fromList, count, listCount]
  | cons y ys ih =>
    simp only [fromList, listCount, insert_count, ih]

/-- `toSortedList` preserves element multiplicities. -/
theorem toSortedList_count (x : Nat) (h : Heap) :
    listCount x (toSortedList h) = count x h := by
  fun_induction toSortedList h with
  | case1 => simp [listCount, count]
  | case2 v l r ih =>
    simp only [listCount, count, ih, merge_count]
    omega

/-- Membership in a list is equivalent to positive `listCount`. -/
theorem list_mem_iff_count_pos (x : Nat) (xs : List Nat) :
    x ∈ xs ↔ 0 < listCount x xs := by
  induction xs with
  | nil => simp [listCount]
  | cons y ys ih =>
    simp only [List.mem_cons, listCount, ih]
    by_cases hxy : x = y
    · subst hxy; simp; omega
    · simp only [hxy, ↓reduceIte, Nat.zero_add, false_or]

/-- `toSortedList` produces a sorted list when given a valid min-heap. -/
theorem toSortedList_sorted {h : Heap} (hh : IsHeap h) : Sorted (toSortedList h) := by
  fun_induction toSortedList h with
  | case1 => simp [Sorted]
  | case2 v l r ih =>
    rcases hh with ⟨hl, hr, hihl, hihr⟩
    have hm_heap : IsHeap (merge l r) := merge_isHeap hihl hihr
    have hsorted_tail : Sorted (toSortedList (merge l r)) := ih hm_heap
    cases htail : toSortedList (merge l r) with
    | nil => simp [Sorted]
    | cons b rest =>
      rw [htail] at hsorted_tail
      refine ⟨?_, hsorted_tail⟩
      have hb_in : b ∈ toSortedList (merge l r) := by rw [htail]; exact List.mem_cons_self
      have hb_pos : 0 < listCount b (toSortedList (merge l r)) :=
        (list_mem_iff_count_pos b _).mp hb_in
      rw [toSortedList_count] at hb_pos
      have hb_mem : mem b (merge l r) := (mem_iff_count_pos b _).mpr hb_pos
      rw [mem_merge] at hb_mem
      rcases hb_mem with hbl | hbr
      · exact hl b hbl
      · exact hr b hbr

/-- **Theorem 5 (Heapsort Sortedness):** For every input list `xs`, `heapSort xs` is sorted. -/
theorem heapSort_sorted (xs : List Nat) : Sorted (heapSort xs) :=
  toSortedList_sorted (fromList_isHeap xs)

/-- **Theorem 6 (Heapsort Permutation / Count Preservation):** For every input list `xs` and key `x`,
    `heapSort xs` contains `x` the exact same number of times as `xs`. -/
theorem heapSort_count (x : Nat) (xs : List Nat) :
    listCount x (heapSort xs) = listCount x xs := by
  simp only [heapSort, toSortedList_count, fromList_count]

end Algorithms.BinaryHeapHeapsort

#print axioms Algorithms.BinaryHeapHeapsort.merge_isHeap
#print axioms Algorithms.BinaryHeapHeapsort.merge_count
#print axioms Algorithms.BinaryHeapHeapsort.insert_isHeap
#print axioms Algorithms.BinaryHeapHeapsort.insert_count
#print axioms Algorithms.BinaryHeapHeapsort.findMin_spec
#print axioms Algorithms.BinaryHeapHeapsort.deleteMin_spec
#print axioms Algorithms.BinaryHeapHeapsort.heapSort_sorted
#print axioms Algorithms.BinaryHeapHeapsort.heapSort_count
