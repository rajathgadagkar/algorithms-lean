/-
  Theorem 32: AVL Trees — Height Balance, Rotations & O(log n) Height Bound
  (Adelson-Velsky & Landis 1962)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.AVLTreeBalance

/-- Binary tree storing natural-number keys. -/
inductive AVLTree where
  | empty : AVLTree
  | node : AVLTree → Nat → AVLTree → AVLTree

/-- Height of a binary tree (0 for empty, `max (height l) (height r) + 1` for a node). -/
def height : AVLTree → Nat
  | .empty => 0
  | .node l _ r => max (height l) (height r) + 1

/-- Number of nodes in a binary tree. -/
def size : AVLTree → Nat
  | .empty => 0
  | .node l _ r => 1 + size l + size r

/-- Structural membership predicate. -/
def mem (x : Nat) : AVLTree → Prop
  | .empty => False
  | .node l k r => x = k ∨ mem x l ∨ mem x r

/-- Strict binary search tree ordering invariant. -/
def IsBST : AVLTree → Prop
  | .empty => True
  | .node l k r =>
      (∀ y, mem y l → y < k) ∧
      (∀ y, mem y r → k < y) ∧
      IsBST l ∧ IsBST r

/-- AVL height-balance invariant: `|height l - height r| ≤ 1` at every node. -/
def IsAVL : AVLTree → Prop
  | .empty => True
  | .node l _ r =>
      height l ≤ height r + 1 ∧
      height r ≤ height l + 1 ∧
      IsAVL l ∧ IsAVL r

/-- Single right rotation. -/
def rotateRight : AVLTree → AVLTree
  | .node (.node ll lk lr) k r => .node ll lk (.node lr k r)
  | t => t

/-- Single left rotation. -/
def rotateLeft : AVLTree → AVLTree
  | .node l k (.node rl rk rr) => .node (.node l k rl) rk rr
  | t => t

/-- Double left-right rotation. -/
def rotateLeftRight : AVLTree → AVLTree
  | .node l k r => rotateRight (.node (rotateLeft l) k r)
  | t => t

/-- Double right-left rotation. -/
def rotateRightLeft : AVLTree → AVLTree
  | .node l k r => rotateLeft (.node l k (rotateRight r))
  | t => t

/-- Rebalances a node whose children differ in height by at most 2. -/
def balance (l : AVLTree) (k : Nat) (r : AVLTree) : AVLTree :=
  if height l = height r + 2 then
    match l with
    | .node ll _ lr =>
        if height lr ≤ height ll then
          rotateRight (.node l k r)
        else
          rotateLeftRight (.node l k r)
    | .empty => .node l k r
  else if height r = height l + 2 then
    match r with
    | .node rl _ rr =>
        if height rl ≤ height rr then
          rotateLeft (.node l k r)
        else
          rotateRightLeft (.node l k r)
    | .empty => .node l k r
  else
    .node l k r

/-- AVL insertion (no duplicate keys), rebalancing on the way back up. -/
def insert (x : Nat) : AVLTree → AVLTree
  | .empty => .node .empty x .empty
  | .node l k r =>
      if x < k then balance (insert x l) k r
      else if k < x then balance l k (insert x r)
      else .node l k r

/-- Fibonacci sequence (`fib 0 = 0`, `fib 1 = 1`, `fib (n + 2) = fib (n + 1) + fib n`). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-! ### Part 1: Rotations Preserve Membership and `IsBST` -/

/-- `rotateRight` preserves membership. -/
theorem mem_rotateRight (x : Nat) (t : AVLTree) :
    mem x (rotateRight t) ↔ mem x t := by
  cases t with
  | empty => simp [rotateRight]
  | node l k r =>
    cases l with
    | empty => simp [rotateRight]
    | node ll lk lr =>
      simp only [rotateRight, mem]
      constructor
      · rintro (h | h | h | h | h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr h)
      · rintro (h | (h | h | h) | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- `rotateLeft` preserves membership. -/
theorem mem_rotateLeft (x : Nat) (t : AVLTree) :
    mem x (rotateLeft t) ↔ mem x t := by
  cases t with
  | empty => simp [rotateLeft]
  | node l k r =>
    cases r with
    | empty => simp [rotateLeft]
    | node rl rk rr =>
      simp only [rotateLeft, mem]
      constructor
      · rintro (h | (h | h | h) | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | (h | h | h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr h)

/-- `rotateLeftRight` preserves membership. -/
theorem mem_rotateLeftRight (x : Nat) (t : AVLTree) :
    mem x (rotateLeftRight t) ↔ mem x t := by
  cases t with
  | empty => simp [rotateLeftRight]
  | node l k r =>
    simp only [rotateLeftRight, mem_rotateRight, mem, mem_rotateLeft]

/-- `rotateRightLeft` preserves membership. -/
theorem mem_rotateRightLeft (x : Nat) (t : AVLTree) :
    mem x (rotateRightLeft t) ↔ mem x t := by
  cases t with
  | empty => simp [rotateRightLeft]
  | node l k r =>
    simp only [rotateRightLeft, mem_rotateLeft, mem, mem_rotateRight]

/-- **Theorem 1a (`rotateRight` Preserves `IsBST`):** -/
theorem rotateRight_isBST {t : AVLTree} (ht : IsBST t) : IsBST (rotateRight t) := by
  cases t with
  | empty => exact ht
  | node l k r =>
    cases l with
    | empty => exact ht
    | node ll lk lr =>
      simp only [rotateRight]
      rcases ht with ⟨hl_lt, hr_gt, ⟨hll_lt, hlr_gt, hll_bst, hlr_bst⟩, hr_bst⟩
      have hlk_lt_k : lk < k := hl_lt lk (Or.inl rfl)
      refine ⟨hll_lt, ?_, hll_bst, ?_⟩
      · intro y hy
        rcases hy with rfl | hylr | hyr
        · exact hlk_lt_k
        · exact hlr_gt y hylr
        · exact Nat.lt_trans hlk_lt_k (hr_gt y hyr)
      · refine ⟨?_, hr_gt, hlr_bst, hr_bst⟩
        intro y hy
        exact hl_lt y (Or.inr (Or.inr hy))

/-- **Theorem 1b (`rotateLeft` Preserves `IsBST`):** -/
theorem rotateLeft_isBST {t : AVLTree} (ht : IsBST t) : IsBST (rotateLeft t) := by
  cases t with
  | empty => exact ht
  | node l k r =>
    cases r with
    | empty => exact ht
    | node rl rk rr =>
      simp only [rotateLeft]
      rcases ht with ⟨hl_lt, hr_gt, hl_bst, ⟨hrl_lt, hrr_gt, hrl_bst, hrr_bst⟩⟩
      have hk_lt_rk : k < rk := hr_gt rk (Or.inl rfl)
      refine ⟨?_, hrr_gt, ?_, hrr_bst⟩
      · intro y hy
        rcases hy with rfl | hyl | hyrl
        · exact hk_lt_rk
        · exact Nat.lt_trans (hl_lt y hyl) hk_lt_rk
        · exact hrl_lt y hyrl
      · refine ⟨hl_lt, ?_, hl_bst, hrl_bst⟩
        intro y hy
        exact hr_gt y (Or.inr (Or.inl hy))

/-- **Theorem 1c (`rotateLeftRight` Preserves `IsBST`):** -/
theorem rotateLeftRight_isBST {t : AVLTree} (ht : IsBST t) : IsBST (rotateLeftRight t) := by
  cases t with
  | empty => exact ht
  | node l k r =>
    simp only [rotateLeftRight]
    apply rotateRight_isBST
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    refine ⟨?_, hr_gt, rotateLeft_isBST hl_bst, hr_bst⟩
    intro y hy
    rw [mem_rotateLeft] at hy
    exact hl_lt y hy

/-- **Theorem 1d (`rotateRightLeft` Preserves `IsBST`):** -/
theorem rotateRightLeft_isBST {t : AVLTree} (ht : IsBST t) : IsBST (rotateRightLeft t) := by
  cases t with
  | empty => exact ht
  | node l k r =>
    simp only [rotateRightLeft]
    apply rotateLeft_isBST
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    refine ⟨hl_lt, ?_, hl_bst, rotateRight_isBST hr_bst⟩
    intro y hy
    rw [mem_rotateRight] at hy
    exact hr_gt y hy

/-- `balance` preserves membership. -/
theorem mem_balance (x : Nat) (l : AVLTree) (k : Nat) (r : AVLTree) :
    mem x (balance l k r) ↔ mem x (.node l k r) := by
  unfold balance
  by_cases h1 : height l = height r + 2
  · simp only [h1, ↓reduceIte]
    cases l with
    | empty => rfl
    | node ll lk lr =>
      by_cases hle : height lr ≤ height ll
      · simp only [hle, ↓reduceIte]; exact mem_rotateRight x _
      · simp only [hle, ↓reduceIte]; exact mem_rotateLeftRight x _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : height r = height l + 2
    · simp only [h2, ↓reduceIte]
      cases r with
      | empty => rfl
      | node rl rk rr =>
        by_cases hle : height rl ≤ height rr
        · simp only [hle, ↓reduceIte]; exact mem_rotateLeft x _
        · simp only [hle, ↓reduceIte]; exact mem_rotateRightLeft x _
    · simp only [h2, ↓reduceIte]

/-- `balance` preserves `IsBST`. -/
theorem balance_isBST {l : AVLTree} {k : Nat} {r : AVLTree}
    (ht : IsBST (.node l k r)) : IsBST (balance l k r) := by
  unfold balance
  by_cases h1 : height l = height r + 2
  · simp only [h1, ↓reduceIte]
    cases l with
    | empty => exact ht
    | node ll lk lr =>
      by_cases hle : height lr ≤ height ll
      · simp only [hle, ↓reduceIte]; exact rotateRight_isBST ht
      · simp only [hle, ↓reduceIte]; exact rotateLeftRight_isBST ht
  · simp only [h1, ↓reduceIte]
    by_cases h2 : height r = height l + 2
    · simp only [h2, ↓reduceIte]
      cases r with
      | empty => exact ht
      | node rl rk rr =>
        by_cases hle : height rl ≤ height rr
        · simp only [hle, ↓reduceIte]; exact rotateLeft_isBST ht
        · simp only [hle, ↓reduceIte]; exact rotateRightLeft_isBST ht
    · simp only [h2, ↓reduceIte]; exact ht

/-! ### Part 2: `balance` Restores `IsAVL` and Controls Height -/

/-- When `l` and `r` are AVL trees whose heights differ by at most 2, `balance l k r` is AVL
    and its height lies in `[max (height l) (height r), max (height l) (height r) + 1]`. -/
theorem balance_isAVL_and_height {l : AVLTree} (k : Nat) {r : AVLTree}
    (hl : IsAVL l) (hr : IsAVL r)
    (hdiff1 : height l ≤ height r + 2) (hdiff2 : height r ≤ height l + 2) :
    IsAVL (balance l k r) ∧
    max (height l) (height r) ≤ height (balance l k r) ∧
    height (balance l k r) ≤ max (height l) (height r) + 1 := by
  unfold balance
  by_cases hleft_heavy : height l = height r + 2
  · simp only [hleft_heavy, ↓reduceIte]
    cases l with
    | empty =>
      simp only [height] at hleft_heavy
      omega
    | node ll lk lr =>
      rcases hl with ⟨hll_lr, hlr_ll, hll_avl, hlr_avl⟩
      simp only [height] at hleft_heavy
      by_cases hll_ge : height lr ≤ height ll
      · simp only [hll_ge, ↓reduceIte, rotateRight, IsAVL, height]
        refine ⟨⟨?_, ?_, hll_avl, ⟨?_, ?_, hlr_avl, hr⟩⟩, ?_, ?_⟩ <;> omega
      · simp only [hll_ge, ↓reduceIte]
        cases lr with
        | empty =>
          simp only [height] at hll_ge
          omega
        | node lrl lrk lrr =>
          rcases hlr_avl with ⟨hlrl_lrr, hlrr_lrl, hlrl_avl, hlrr_avl⟩
          simp only [rotateLeftRight, rotateLeft, rotateRight, IsAVL, height] at hleft_heavy hll_lr hlr_ll hll_ge ⊢
          refine ⟨⟨?_, ?_, ⟨?_, ?_, hll_avl, hlrl_avl⟩, ⟨?_, ?_, hlrr_avl, hr⟩⟩, ?_, ?_⟩ <;> omega
  · simp only [hleft_heavy, ↓reduceIte]
    by_cases hright_heavy : height r = height l + 2
    · simp only [hright_heavy, ↓reduceIte]
      cases r with
      | empty =>
        simp only [height] at hright_heavy
        omega
      | node rl rk rr =>
        rcases hr with ⟨hrl_rr, hrr_rl, hrl_avl, hrr_avl⟩
        simp only [height] at hright_heavy
        by_cases hrr_ge : height rl ≤ height rr
        · simp only [hrr_ge, ↓reduceIte, rotateLeft, IsAVL, height]
          refine ⟨⟨?_, ?_, ⟨?_, ?_, hl, hrl_avl⟩, hrr_avl⟩, ?_, ?_⟩ <;> omega
        · simp only [hrr_ge, ↓reduceIte]
          cases rl with
          | empty =>
            simp only [height] at hrr_ge
            omega
          | node rll rlk rlr =>
            rcases hrl_avl with ⟨hrll_rlr, hrlr_rll, hrll_avl, hrlr_avl⟩
            simp only [rotateRightLeft, rotateRight, rotateLeft, IsAVL, height] at hright_heavy hrl_rr hrr_rl hrr_ge ⊢
            refine ⟨⟨?_, ?_, ⟨?_, ?_, hl, hrll_avl⟩, ⟨?_, ?_, hrlr_avl, hrr_avl⟩⟩, ?_, ?_⟩ <;> omega
    · simp only [hright_heavy, ↓reduceIte, IsAVL, height]
      refine ⟨⟨?_, ?_, hl, hr⟩, ?_, ?_⟩ <;> omega

/-! ### Part 3: Insertion Correctness (`mem`, `IsBST`, `IsAVL`, Height Bound) -/

/-- **Theorem 2a (Insertion Membership):** `mem y (insert x t) ↔ y = x ∨ mem y t`. -/
theorem mem_insert (t : AVLTree) (x y : Nat) :
    mem y (insert x t) ↔ y = x ∨ mem y t := by
  induction t with
  | empty => simp [insert, mem]
  | node l k r ihl ihr =>
    simp only [insert]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte, mem_balance, mem, ihl]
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
      · simp only [hlt, hgt, ↓reduceIte, mem_balance, mem, ihr]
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
      · simp only [hlt, hgt, ↓reduceIte, mem]
        have heq : x = k := by omega
        subst heq
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact h

/-- **Theorem 2b (Insertion Preserves `IsBST`):** -/
theorem insert_isBST {t : AVLTree} (ht : IsBST t) (x : Nat) :
    IsBST (insert x t) := by
  induction t with
  | empty =>
    simp [insert, IsBST, mem]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩
    simp only [insert]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte]
      apply balance_isBST
      refine ⟨?_, hr_gt, ihl hl_bst, hr_bst⟩
      intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl | hyl
      · exact hlt
      · exact hl_lt y hyl
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte]
        apply balance_isBST
        refine ⟨hl_lt, ?_, hl_bst, ihr hr_bst⟩
        intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hyr
        · exact hgt
        · exact hr_gt y hyr
      · simp only [hlt, hgt, ↓reduceIte]
        exact ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩

/-- **Theorem 2c (Insertion Preserves `IsAVL` and Increases Height by at Most 1):** -/
theorem insert_isAVL_and_height {t : AVLTree} (ht : IsAVL t) (x : Nat) :
    IsAVL (insert x t) ∧
    height t ≤ height (insert x t) ∧
    height (insert x t) ≤ height t + 1 := by
  induction t with
  | empty =>
    simp [insert, IsAVL, height]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_r, hr_l, hl_avl, hr_avl⟩
    simp only [insert]
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte]
      rcases ihl hl_avl with ⟨hl'_avl, hl'_ge, hl'_le⟩
      have hb := balance_isAVL_and_height k hl'_avl hr_avl (by omega) (by omega)
      rcases hb with ⟨havl, hge, hle⟩
      refine ⟨havl, ?_, ?_⟩
      · by_cases hcases : height (insert x l) = height r + 2
        · simp only [height]; omega
        · have hno : balance (insert x l) k r = .node (insert x l) k r := by
            unfold balance
            have h1 : ¬ (height (insert x l) = height r + 2) := hcases
            have h2 : ¬ (height r = height (insert x l) + 2) := by omega
            simp [h1, h2]
          rw [hno]; simp only [height]; omega
      · simp only [height]; omega
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte]
        rcases ihr hr_avl with ⟨hr'_avl, hr'_ge, hr'_le⟩
        have hb := balance_isAVL_and_height k hl_avl hr'_avl (by omega) (by omega)
        rcases hb with ⟨havl, hge, hle⟩
        refine ⟨havl, ?_, ?_⟩
        · by_cases hcases : height (insert x r) = height l + 2
          · simp only [height]; omega
          · have hno : balance l k (insert x r) = .node l k (insert x r) := by
              unfold balance
              have h1 : ¬ (height l = height (insert x r) + 2) := by omega
              have h2 : ¬ (height (insert x r) = height l + 2) := hcases
              simp [h1, h2]
            rw [hno]; simp only [height]; omega
        · simp only [height]; omega
      · simp only [hlt, hgt, ↓reduceIte]
        exact ⟨⟨hl_r, hr_l, hl_avl, hr_avl⟩, Nat.le_refl _, Nat.le_succ _⟩

/-- Corollary: `insert` preserves `IsAVL`. -/
theorem insert_isAVL {t : AVLTree} (ht : IsAVL t) (x : Nat) : IsAVL (insert x t) :=
  (insert_isAVL_and_height ht x).1

/-! ### Part 4: Fibonacci Lower Bound & O(log n) Height Bound -/

/-- Fibonacci is non-decreasing. -/
theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · apply Nat.le_trans (ih hab)
      cases b with
      | zero => simp [fib]
      | succ b' => simp only [fib]; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- **Theorem 3 (Fibonacci Size Lower Bound):** Every AVL tree of height `h` has at least
    `fib (h + 2) - 1` nodes, i.e., `fib (height t + 2) ≤ size t + 1`. -/
theorem avl_fib_lower_bound {t : AVLTree} (ht : IsAVL t) :
    fib (height t + 2) ≤ size t + 1 := by
  induction t with
  | empty =>
    simp [height, size, fib]
  | node l k r ihl ihr =>
    rcases ht with ⟨hl_r, hr_l, hl_avl, hr_avl⟩
    have hsl := ihl hl_avl
    have hsr := ihr hr_avl
    simp only [height, size]
    by_cases hlr : height l ≥ height r
    · have hmax : max (height l) (height r) = height l := Nat.max_eq_left hlr
      rw [hmax]
      cases hl0 : height l with
      | zero =>
        simp [fib]; omega
      | succ h =>
        rw [hl0] at hsl hl_r
        have hfib_r : fib (h + 2) ≤ fib (height r + 2) := fib_mono (by omega)
        have hstep : fib (h + 1 + 1 + 2) = fib (h + 1 + 2) + fib (h + 2) := rfl
        rw [hstep]
        omega
    · have hmax : max (height l) (height r) = height r := Nat.max_eq_right (by omega)
      rw [hmax]
      cases hr0 : height r with
      | zero =>
        simp [fib]; omega
      | succ h =>
        rw [hr0] at hsr hr_l
        have hfib_l : fib (h + 2) ≤ fib (height l + 2) := fib_mono (by omega)
        have hstep : fib (h + 1 + 1 + 2) = fib (h + 1 + 2) + fib (h + 2) := rfl
        rw [hstep]
        omega

/-- Exponential lower bound on Fibonacci numbers: `2 ^ k ≤ fib (2 * k + 1)`. -/
theorem pow2_le_fib (k : Nat) : 2 ^ k ≤ fib (2 * k + 1) := by
  induction k with
  | zero => simp [fib]
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1]
    simp only [fib]
    have hmono : fib (2 * k + 1) ≤ fib (2 * k + 2) := fib_mono (by omega)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    omega

/-- **Theorem 4 (Logarithmic Height Bound):** For every AVL tree `t`,
    `2 ^ ((height t + 1) / 2) ≤ size t + 1`, establishing `height t = O(log (size t + 1))`. -/
theorem avl_height_log_bound {t : AVLTree} (ht : IsAVL t) :
    2 ^ ((height t + 1) / 2) ≤ size t + 1 := by
  have hfib := avl_fib_lower_bound ht
  have hpow := pow2_le_fib ((height t + 1) / 2)
  have hmono : fib (2 * ((height t + 1) / 2) + 1) ≤ fib (height t + 2) := fib_mono (by omega)
  omega

end Algorithms.AVLTreeBalance

#print axioms Algorithms.AVLTreeBalance.rotateRight_isBST
#print axioms Algorithms.AVLTreeBalance.rotateLeft_isBST
#print axioms Algorithms.AVLTreeBalance.rotateLeftRight_isBST
#print axioms Algorithms.AVLTreeBalance.rotateRightLeft_isBST
#print axioms Algorithms.AVLTreeBalance.mem_insert
#print axioms Algorithms.AVLTreeBalance.insert_isBST
#print axioms Algorithms.AVLTreeBalance.insert_isAVL_and_height
#print axioms Algorithms.AVLTreeBalance.avl_fib_lower_bound
#print axioms Algorithms.AVLTreeBalance.avl_height_log_bound
