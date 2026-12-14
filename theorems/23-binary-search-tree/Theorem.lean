/-
  Theorem 23: Binary Search Trees — Ordering Invariant, Search, Insertion, Deletion & In-Order Sorting
  (Windley 1960, Booth–Colin 1960)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.BinarySearchTree

/-- Binary search tree storing natural-number keys. -/
inductive BST where
  | empty : BST
  | node : BST → Nat → BST → BST

/-- Membership predicate for a binary search tree. -/
def mem (x : Nat) : BST → Prop
  | .empty => False
  | .node l k r => x = k ∨ mem x l ∨ mem x r

/-- Strict binary search tree ordering invariant: every key in the left subtree is
    strictly smaller than the root, every key in the right subtree is strictly larger,
    and both subtrees recursively satisfy `IsBST`. -/
def IsBST : BST → Prop
  | .empty => True
  | .node l k r =>
      (∀ y, mem y l → y < k) ∧
      (∀ y, mem y r → k < y) ∧
      IsBST l ∧ IsBST r

/-- Binary search in a BST. -/
def search (x : Nat) : BST → Bool
  | .empty => false
  | .node l k r =>
      if x < k then search x l
      else if k < x then search x r
      else true

/-- Insertion into a BST (no duplicate keys). -/
def insert (x : Nat) : BST → BST
  | .empty => .node .empty x .empty
  | .node l k r =>
      if x < k then .node (insert x l) k r
      else if k < x then .node l k (insert x r)
      else .node l k r

/-- Extracts and removes the minimum key from a non-empty BST. -/
def deleteMin : BST → Option (Nat × BST)
  | .empty => none
  | .node l k r =>
      match deleteMin l with
      | none => some (k, r)
      | some (m, l') => some (m, .node l' k r)

/-- Deletion of a key from a BST using in-order successor replacement. -/
def delete (x : Nat) : BST → BST
  | .empty => .empty
  | .node l k r =>
      if x < k then .node (delete x l) k r
      else if k < x then .node l k (delete x r)
      else
        match deleteMin r with
        | none => l
        | some (m, r') => .node l m r'

/-- In-order traversal of a BST. -/
def inorder : BST → List Nat
  | .empty => []
  | .node l k r => inorder l ++ (k :: inorder r)

/-- Strictly increasing list predicate. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

/-! ### Part 1: Search Correctness -/

/-- **Theorem 1 (Search Correctness):** On any valid BST, `search x t = true ↔ mem x t`. -/
theorem search_correct {t : BST} (ht : IsBST t) (x : Nat) :
    search x t = true ↔ mem x t := by
  induction t with
  | empty =>
    simp [search, mem]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [search, mem]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte]
      rw [ihl hl_bst]
      constructor
      · intro h; exact Or.inr (Or.inl h)
      · intro h
        rcases h with rfl | hl | hr
        · omega
        · exact hl
        · have := hr_gt x hr; omega
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte]
        rw [ihr hr_bst]
        constructor
        · intro h; exact Or.inr (Or.inr h)
        · intro h
          rcases h with rfl | hl | hr
          · omega
          · have := hl_lt x hl; omega
          · exact hr
      · simp only [hlt, hgt, ↓reduceIte]
        have heq : x = k := by omega
        simp [heq]

/-! ### Part 2: Insertion Correctness -/

/-- Membership specification of `insert`: `mem y (insert x t) ↔ y = x ∨ mem y t`. -/
theorem mem_insert (t : BST) (x y : Nat) :
    mem y (insert x t) ↔ y = x ∨ mem y t := by
  induction t with
  | empty =>
    simp [insert, mem]
  | node l k r ihl ihr =>
    simp only [insert]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte, mem, ihl]
      constructor
      · rintro (h | (h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr h)
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte, mem, ihr]
        constructor
        · rintro (h | h | (h | h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      · have heq : x = k := by omega
        subst heq
        simp only [hlt, ↓reduceIte, mem]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact h

/-- **Theorem 2 (Insertion Invariant Preservation):** `insert x` preserves `IsBST`. -/
theorem insert_isBST {t : BST} (ht : IsBST t) (x : Nat) :
    IsBST (insert x t) := by
  induction t with
  | empty =>
    simp [insert, IsBST, mem]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [insert]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte, IsBST]
      refine ⟨?_, hr_gt, ihl hl_bst, hr_bst⟩
      intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl | hyl
      · exact hlt
      · exact hl_lt y hyl
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte, IsBST]
        refine ⟨hl_lt, ?_, hl_bst, ihr hr_bst⟩
        intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hyr
        · exact hgt
        · exact hr_gt y hyr
      · simp only [hlt, hgt, ↓reduceIte, IsBST]
        exact ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩

/-! ### Part 3: Deletion Correctness -/

private theorem deleteMin_none_iff (t : BST) :
    deleteMin t = none ↔ t = .empty := by
  cases t with
  | empty => simp [deleteMin]
  | node l k r =>
    simp only [deleteMin]
    cases deleteMin l <;> simp

private theorem deleteMin_spec {t : BST} (ht : IsBST t) {m : Nat} {t' : BST}
    (hdm : deleteMin t = some (m, t')) :
    IsBST t' ∧
    mem m t ∧
    (∀ y, mem y t → m ≤ y) ∧
    (∀ y, mem y t' ↔ y ≠ m ∧ mem y t) := by
  induction t generalizing m t' with
  | empty =>
    simp [deleteMin] at hdm
  | node l k r ihl _ =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [deleteMin] at hdm
    cases hdl : deleteMin l with
    | none =>
      rw [hdl] at hdm
      simp only [Option.some.injEq, Prod.mk.injEq] at hdm
      rcases hdm with ⟨hmk, rfl⟩
      subst hmk
      have hl_emp : l = .empty := (deleteMin_none_iff l).mp hdl
      subst hl_emp
      refine ⟨hr_bst, Or.inl rfl, ?_, ?_⟩
      · intro y hy
        simp only [mem] at hy
        rcases hy with rfl | hfalse | hyr
        · exact Nat.le_refl _
        · cases hfalse
        · exact Nat.le_of_lt (hr_gt y hyr)
      · intro y
        simp only [mem]
        constructor
        · intro hyr
          have hky := hr_gt y hyr
          exact ⟨by omega, Or.inr (Or.inr hyr)⟩
        · rintro ⟨hne, rfl | hfalse | hyr⟩
          · exact absurd rfl hne
          · cases hfalse
          · exact hyr
    | some p =>
      rcases p with ⟨m', l'⟩
      rw [hdl] at hdm
      simp only [Option.some.injEq, Prod.mk.injEq] at hdm
      rcases hdm with ⟨hmm', rfl⟩
      subst hmm'
      have ⟨hl'_bst, hm_l, hm_min, hl'_mem⟩ := ihl hl_bst hdl
      have hmk : m' < k := hl_lt m' hm_l
      refine ⟨?_, Or.inr (Or.inl hm_l), ?_, ?_⟩
      · refine ⟨?_, hr_gt, hl'_bst, hr_bst⟩
        intro y hy
        exact hl_lt y ((hl'_mem y).mp hy).2
      · intro y hy
        rcases hy with rfl | hyl | hyr
        · exact Nat.le_of_lt hmk
        · exact hm_min y hyl
        · have hky := hr_gt y hyr; omega
      · intro y
        simp only [mem, hl'_mem]
        constructor
        · intro h
          rcases h with rfl | ⟨hne, hyl⟩ | hyr
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨hne, Or.inr (Or.inl hyl)⟩
          · have hky := hr_gt y hyr
            exact ⟨by omega, Or.inr (Or.inr hyr)⟩
        · rintro ⟨hne, rfl | hyl | hyr⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hne, hyl⟩)
          · exact Or.inr (Or.inr hyr)

/-- Membership specification of `delete`: on any valid BST,
    `mem y (delete x t) ↔ y ≠ x ∧ mem y t`. -/
theorem mem_delete {t : BST} (ht : IsBST t) (x y : Nat) :
    mem y (delete x t) ↔ y ≠ x ∧ mem y t := by
  induction t with
  | empty =>
    simp [delete, mem]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [delete]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte, mem, ihl hl_bst]
      constructor
      · intro h
        rcases h with rfl | ⟨hne, hyl⟩ | hyr
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨hne, Or.inr (Or.inl hyl)⟩
        · have := hr_gt y hyr; exact ⟨by omega, Or.inr (Or.inr hyr)⟩
      · rintro ⟨hne, rfl | hyl | hyr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hne, hyl⟩)
        · exact Or.inr (Or.inr hyr)
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte, mem, ihr hr_bst]
        constructor
        · intro h
          rcases h with rfl | hyl | ⟨hne, hyr⟩
          · exact ⟨by omega, Or.inl rfl⟩
          · have := hl_lt y hyl; exact ⟨by omega, Or.inr (Or.inl hyl)⟩
          · exact ⟨hne, Or.inr (Or.inr hyr)⟩
        · rintro ⟨hne, rfl | hyl | hyr⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hyl)
          · exact Or.inr (Or.inr ⟨hne, hyr⟩)
      · have heq : x = k := by omega
        subst heq
        simp only [hlt, ↓reduceIte]
        cases hdr : deleteMin r with
        | none =>
          have hr_emp : r = .empty := (deleteMin_none_iff r).mp hdr
          subst hr_emp
          simp only [mem]
          constructor
          · intro hyl
            have := hl_lt y hyl
            exact ⟨by omega, Or.inr (Or.inl hyl)⟩
          · rintro ⟨hne, rfl | hyl | hfalse⟩
            · exact absurd rfl hne
            · exact hyl
            · cases hfalse
        | some p =>
          rcases p with ⟨m, r'⟩
          have ⟨_, hm_r, _, hr'_mem⟩ := deleteMin_spec hr_bst hdr
          simp only [mem, hr'_mem]
          constructor
          · intro h
            rcases h with rfl | hyl | ⟨_, hyr⟩
            · have := hr_gt y hm_r
              exact ⟨by omega, Or.inr (Or.inr hm_r)⟩
            · have := hl_lt y hyl
              exact ⟨by omega, Or.inr (Or.inl hyl)⟩
            · have := hr_gt y hyr
              exact ⟨by omega, Or.inr (Or.inr hyr)⟩
          · rintro ⟨hne, rfl | hyl | hyr⟩
            · exact absurd rfl hne
            · exact Or.inr (Or.inl hyl)
            · by_cases hym : y = m
              · exact Or.inl hym
              · exact Or.inr (Or.inr ⟨hym, hyr⟩)

/-- **Theorem 3 (Deletion Invariant Preservation):** `delete x` preserves `IsBST`. -/
theorem delete_isBST {t : BST} (ht : IsBST t) (x : Nat) :
    IsBST (delete x t) := by
  induction t with
  | empty =>
    simp [delete, IsBST]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [delete]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte, IsBST]
      refine ⟨?_, hr_gt, ihl hl_bst, hr_bst⟩
      intro y hy
      rw [mem_delete hl_bst] at hy
      exact hl_lt y hy.2
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte, IsBST]
        refine ⟨hl_lt, ?_, hl_bst, ihr hr_bst⟩
        intro y hy
        rw [mem_delete hr_bst] at hy
        exact hr_gt y hy.2
      · simp only [hlt, hgt, ↓reduceIte]
        cases hdr : deleteMin r with
        | none =>
          exact hl_bst
        | some p =>
          rcases p with ⟨m, r'⟩
          have ⟨hr'_bst, hm_r, hm_min, hr'_mem⟩ := deleteMin_spec hr_bst hdr
          have hkm : k < m := hr_gt m hm_r
          refine ⟨?_, ?_, hl_bst, hr'_bst⟩
          · intro y hyl
            have := hl_lt y hyl
            omega
          · intro y hyr'
            have ⟨hne, hyr⟩ := (hr'_mem y).mp hyr'
            have hle := hm_min y hyr
            omega

/-! ### Part 4: In-Order Traversal Yields a Strictly Sorted List -/

/-- `inorder t` contains the exact same keys as `t`. -/
theorem mem_inorder (t : BST) (x : Nat) :
    x ∈ inorder t ↔ mem x t := by
  induction t with
  | empty => simp [inorder, mem]
  | node l k r ihl ihr =>
    simp only [inorder, List.mem_append, List.mem_cons, mem, ihl, ihr]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem strictlySorted_cons {k : Nat} {xs : List Nat}
    (hxs : StrictlySorted xs) (hlt : ∀ y ∈ xs, k < y) :
    StrictlySorted (k :: xs) := by
  cases xs with
  | nil => simp [StrictlySorted]
  | cons a rest =>
    exact ⟨hlt a (List.mem_cons_self ..), hxs⟩

private theorem strictlySorted_append {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hlt : ∀ a ∈ xs, ∀ b ∈ ys, a < b) :
    StrictlySorted (xs ++ ys) := by
  induction xs with
  | nil => exact hys
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append]
      exact strictlySorted_cons hys (fun b hb => hlt a (List.mem_cons_self ..) b hb)
    | cons b rest' =>
      simp only [List.cons_append]
      rcases hxs with ⟨hab, hrest⟩
      refine ⟨hab, ih hrest ?_⟩
      intro x hx y hy
      exact hlt x (List.mem_cons_of_mem a hx) y hy

/-- **Theorem 4 (In-Order Sorting):** The in-order traversal of any valid BST is
    strictly sorted in ascending order. -/
theorem inorder_strictlySorted {t : BST} (ht : IsBST t) :
    StrictlySorted (inorder t) := by
  induction t with
  | empty => simp [inorder, StrictlySorted]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [inorder]
    have hright : StrictlySorted (k :: inorder r) :=
      strictlySorted_cons (ihr hr_bst) (fun y hy => hr_gt y ((mem_inorder r y).mp hy))
    apply strictlySorted_append (ihl hl_bst) hright
    intro a ha b hb
    have hak : a < k := hl_lt a ((mem_inorder l a).mp ha)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hbr
    · exact hak
    · have hkb : k < b := hr_gt b ((mem_inorder r b).mp hbr)
      omega

#print axioms search_correct
#print axioms mem_insert
#print axioms insert_isBST
#print axioms mem_delete
#print axioms delete_isBST
#print axioms mem_inorder
#print axioms inorder_strictlySorted

end Algorithms.BinarySearchTree
