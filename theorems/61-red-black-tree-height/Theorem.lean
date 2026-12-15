/-
  Theorem 61: Red-Black Trees — Okasaki Insertion & 2 log₂(n + 1) Height Bound
  (Guibas–Sedgewick 1978, Okasaki 1999)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.RedBlackTreeHeight

inductive Color where
  | red
  | black
  deriving DecidableEq, Repr

inductive RBTree where
  | empty
  | node (c : Color) (l : RBTree) (k : Nat) (r : RBTree)
  deriving Repr

def size : RBTree → Nat
  | .empty => 0
  | .node _ l _ r => size l + size r + 1

def height : RBTree → Nat
  | .empty => 0
  | .node _ l _ r => max (height l) (height r) + 1

def mem (x : Nat) : RBTree → Prop
  | .empty => False
  | .node _ l k r => x = k ∨ mem x l ∨ mem x r

def IsBST : RBTree → Prop
  | .empty => True
  | .node _ l k r =>
      (∀ y, mem y l → y < k) ∧
      (∀ y, mem y r → k < y) ∧
      IsBST l ∧ IsBST r

def isBlack : RBTree → Prop
  | .empty => True
  | .node .black _ _ _ => True
  | .node .red _ _ _ => False

def IsRB : Nat → RBTree → Prop
  | bh, .empty => bh = 0
  | bh, .node .red l _ r => isBlack l ∧ isBlack r ∧ IsRB bh l ∧ IsRB bh r
  | bh, .node .black l _ r => ∃ bh', bh = bh' + 1 ∧ IsRB bh' l ∧ IsRB bh' r

/-- A tree is `NearlyRB bh` if it is a valid `IsRB bh` tree, except that a red
    root is permitted to have a red child (while both subtrees are `IsRB bh`). -/
def NearlyRB (bh : Nat) : RBTree → Prop
  | .empty => bh = 0
  | .node .red l _ r => IsRB bh l ∧ IsRB bh r
  | .node .black l _ r => ∃ bh', bh = bh' + 1 ∧ IsRB bh' l ∧ IsRB bh' r

/-- Okasaki's 4-case rebalancing function. -/
def balance : Color → RBTree → Nat → RBTree → RBTree
  | .black, .node .red (.node .red a x b) y c, z, d =>
      .node .red (.node .black a x b) y (.node .black c z d)
  | .black, .node .red a x (.node .red b y c), z, d =>
      .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red (.node .red b y c) z d =>
      .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red b y (.node .red c z d) =>
      .node .red (.node .black a x b) y (.node .black c z d)
  | c, a, x, b => .node c a x b

def ins (x : Nat) : RBTree → RBTree
  | .empty => .node .red .empty x .empty
  | .node c l k r =>
      if x < k then balance c (ins x l) k r
      else if k < x then balance c l k (ins x r)
      else .node c l k r

def makeBlack : RBTree → RBTree
  | .empty => .empty
  | .node _ l k r => .node .black l k r

def insert (x : Nat) (t : RBTree) : RBTree :=
  makeBlack (ins x t)

/-! ### Membership & BST Preservation -/

theorem mem_balance (y : Nat) (c : Color) (l : RBTree) (k : Nat) (r : RBTree) :
    mem y (balance c l k r) ↔ y = k ∨ mem y l ∨ mem y r := by
  unfold balance
  split <;> simp only [mem] <;> grind

theorem mem_ins (x y : Nat) (t : RBTree) :
    mem y (ins x t) ↔ y = x ∨ mem y t := by
  induction t with
  | empty =>
    simp [ins, mem]
  | node c l k r ihl ihr =>
    simp only [ins]
    split
    · rw [mem_balance, ihl]
      simp only [mem]; grind
    · split
      · rw [mem_balance, ihr]
        simp only [mem]; grind
      · have hxk : x = k := by omega
        subst hxk
        simp only [mem]; grind

theorem mem_makeBlack (y : Nat) (t : RBTree) :
    mem y (makeBlack t) ↔ mem y t := by
  cases t <;> simp [makeBlack, mem]

theorem mem_insert (x y : Nat) (t : RBTree) :
    mem y (insert x t) ↔ y = x ∨ mem y t := by
  simp [insert, mem_makeBlack, mem_ins]

theorem balance_isBST (c : Color) (l : RBTree) (k : Nat) (r : RBTree)
    (hl : ∀ y, mem y l → y < k) (hr : ∀ y, mem y r → k < y)
    (hbl : IsBST l) (hbr : IsBST r) :
    IsBST (balance c l k r) := by
  fun_cases balance c l k r
  · rcases hbl with ⟨hl1, hr1, ⟨hl2, hr2, hba, hbb⟩, hbc⟩
    have hyz : _ < k := hl _ (Or.inl rfl)
    have hxy : _ < _ := hl1 _ (Or.inl rfl)
    refine ⟨?_, ?_, ⟨hl2, hr2, hba, hbb⟩, ?_, hr, hbc, hbr⟩
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | hua | hub
      · exact hxy
      · exact Nat.lt_trans (hl2 u hua) hxy
      · exact hl1 u (Or.inr (Or.inr hub))
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | huc | hud
      · exact hyz
      · exact hr1 u huc
      · exact Nat.lt_trans hyz (hr u hud)
    · intro u hu; exact hl u (Or.inr (Or.inr hu))
  · rcases hbl with ⟨hl1, hr1, hba, ⟨hl2, hr2, hbb, hbc⟩⟩
    have hyz : _ < k := hl _ (Or.inr (Or.inr (Or.inl rfl)))
    have hxy : _ < _ := hr1 _ (Or.inl rfl)
    refine ⟨?_, ?_, ⟨hl1, ?_, hba, hbb⟩, ⟨?_, hr, hbc, hbr⟩⟩
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | hua | hub
      · exact hxy
      · exact Nat.lt_trans (hl1 u hua) hxy
      · exact hl2 u hub
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | huc | hud
      · exact hyz
      · exact hr2 u huc
      · exact Nat.lt_trans hyz (hr u hud)
    · intro u hu; exact hr1 u (Or.inr (Or.inl hu))
    · intro u hu; exact hl u (Or.inr (Or.inr (Or.inr (Or.inr hu))))
  · rcases hbr with ⟨hl1, hr1, ⟨hl2, hr2, hbb, hbc⟩, hbd⟩
    have hxy : k < _ := hr _ (Or.inr (Or.inl (Or.inl rfl)))
    have hyz : _ < _ := hl1 _ (Or.inl rfl)
    refine ⟨?_, ?_, ⟨hl, ?_, hbl, hbb⟩, ⟨?_, hr1, hbc, hbd⟩⟩
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | hua | hub
      · exact hxy
      · exact Nat.lt_trans (hl u hua) hxy
      · exact hl2 u hub
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | huc | hud
      · exact hyz
      · exact hr2 u huc
      · exact Nat.lt_trans hyz (hr1 u hud)
    · intro u hu; exact hr u (Or.inr (Or.inl (Or.inr (Or.inl hu))))
    · intro u hu; exact hl1 u (Or.inr (Or.inr hu))
  · rcases hbr with ⟨hl1, hr1, hbb, ⟨hl2, hr2, hbc, hbd⟩⟩
    have hxy : k < _ := hr _ (Or.inl rfl)
    have hyz : _ < _ := hr1 _ (Or.inl rfl)
    refine ⟨?_, ?_, ⟨hl, ?_, hbl, hbb⟩, ⟨hl2, hr2, hbc, hbd⟩⟩
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | hua | hub
      · exact hxy
      · exact Nat.lt_trans (hl u hua) hxy
      · exact hl1 u hub
    · intro u hu; simp only [mem] at hu
      rcases hu with rfl | huc | hud
      · exact hyz
      · exact hr1 u (Or.inr (Or.inl huc))
      · exact Nat.lt_trans hyz (hr2 u hud)
    · intro u hu; exact hr u (Or.inr (Or.inl hu))
  · exact ⟨hl, hr, hbl, hbr⟩

theorem ins_isBST (x : Nat) (t : RBTree) (h : IsBST t) : IsBST (ins x t) := by
  induction t with
  | empty =>
    simp [ins, IsBST, mem]
  | node c l k r ihl ihr =>
    rcases h with ⟨hl, hr, hbl, hbr⟩
    simp only [ins]
    split
    · rename_i hlt
      apply balance_isBST _ _ _ _ _ hr (ihl hbl) hbr
      intro y hy
      rw [mem_ins] at hy
      rcases hy with rfl | hyl
      · exact hlt
      · exact hl y hyl
    · split
      · rename_i _ hgt
        apply balance_isBST _ _ _ _ hl _ hbl (ihr hbr)
        intro y hy
        rw [mem_ins] at hy
        rcases hy with rfl | hyr
        · exact hgt
        · exact hr y hyr
      · exact ⟨hl, hr, hbl, hbr⟩

theorem makeBlack_isBST (t : RBTree) (h : IsBST t) : IsBST (makeBlack t) := by
  cases t with
  | empty => trivial
  | node c l k r => exact h

theorem insert_isBST (x : Nat) (t : RBTree) (h : IsBST t) : IsBST (insert x t) :=
  makeBlack_isBST _ (ins_isBST x t h)

/-! ### Red-Black Invariant Preservation -/

theorem IsRB.toNearlyRB {bh : Nat} {t : RBTree} (h : IsRB bh t) : NearlyRB bh t := by
  cases t with
  | empty => exact h
  | node c l k r =>
    cases c with
    | red => exact ⟨h.2.2.1, h.2.2.2⟩
    | black => exact h

private theorem no_red_red_left {bh : Nat} {a b c : RBTree} {x y : Nat}
    (h : IsRB bh (.node .red (.node .red a x b) y c)) : False := h.1

private theorem no_red_red_right {bh : Nat} {a b c : RBTree} {x y : Nat}
    (h : IsRB bh (.node .red a x (.node .red b y c))) : False := h.2.1

private theorem balance_isRB_left_aux {bh : Nat} {c : Color} {l r : RBTree} {k : Nat}
    (hc : c = .black) (hl : NearlyRB bh l) (hr : IsRB bh r) :
    IsRB (bh + 1) (balance c l k r) := by
  fun_cases balance c l k r
  · rcases hl with ⟨hab_rb, hc_rb⟩
    rcases hab_rb with ⟨_, _, ha_rb, hb_rb⟩
    exact ⟨trivial, trivial, ⟨bh, rfl, ha_rb, hb_rb⟩, ⟨bh, rfl, hc_rb, hr⟩⟩
  · rcases hl with ⟨ha_rb, hbc_rb⟩
    rcases hbc_rb with ⟨_, _, hb_rb, hc_rb⟩
    exact ⟨trivial, trivial, ⟨bh, rfl, ha_rb, hb_rb⟩, ⟨bh, rfl, hc_rb, hr⟩⟩
  · exact False.elim (no_red_red_left hr)
  · exact False.elim (no_red_red_right hr)
  · subst hc
    refine ⟨bh, rfl, ?_, hr⟩
    cases l with
    | empty => exact hl
    | node cl ll lk lr =>
      cases cl with
      | black => exact hl
      | red =>
        rcases hl with ⟨hll_rb, hlr_rb⟩
        refine ⟨?_, ?_, hll_rb, hlr_rb⟩
        · cases ll with
          | empty => trivial
          | node cll lll llk llr =>
            cases cll with
            | black => trivial
            | red => grind
        · cases lr with
          | empty => trivial
          | node clr lrl lrk lrr =>
            cases clr with
            | black => trivial
            | red => grind

theorem balance_isRB_left {bh : Nat} {l r : RBTree} {k : Nat}
    (hl : NearlyRB bh l) (hr : IsRB bh r) :
    IsRB (bh + 1) (balance .black l k r) :=
  balance_isRB_left_aux rfl hl hr

private theorem balance_isRB_right_aux {bh : Nat} {c : Color} {l r : RBTree} {k : Nat}
    (hc : c = .black) (hl : IsRB bh l) (hr : NearlyRB bh r) :
    IsRB (bh + 1) (balance c l k r) := by
  fun_cases balance c l k r
  · exact False.elim (no_red_red_left hl)
  · exact False.elim (no_red_red_right hl)
  · rcases hr with ⟨hbc_rb, hd_rb⟩
    rcases hbc_rb with ⟨_, _, hb_rb, hc_rb⟩
    exact ⟨trivial, trivial, ⟨bh, rfl, hl, hb_rb⟩, ⟨bh, rfl, hc_rb, hd_rb⟩⟩
  · rcases hr with ⟨hb_rb, hcd_rb⟩
    rcases hcd_rb with ⟨_, _, hc_rb, hd_rb⟩
    exact ⟨trivial, trivial, ⟨bh, rfl, hl, hb_rb⟩, ⟨bh, rfl, hc_rb, hd_rb⟩⟩
  · subst hc
    refine ⟨bh, rfl, hl, ?_⟩
    cases r with
    | empty => exact hr
    | node cr rl rk rr =>
      cases cr with
      | black => exact hr
      | red =>
        rcases hr with ⟨hrl_rb, hrr_rb⟩
        refine ⟨?_, ?_, hrl_rb, hrr_rb⟩
        · cases rl with
          | empty => trivial
          | node crl rll rlk rlr =>
            cases crl with
            | black => trivial
            | red => grind
        · cases rr with
          | empty => trivial
          | node crr rrl rrk rrr =>
            cases crr with
            | black => trivial
            | red => grind

theorem balance_isRB_right {bh : Nat} {l r : RBTree} {k : Nat}
    (hl : IsRB bh l) (hr : NearlyRB bh r) :
    IsRB (bh + 1) (balance .black l k r) :=
  balance_isRB_right_aux rfl hl hr

theorem ins_rb_aux (x : Nat) (t : RBTree) :
    ∀ bh, IsRB bh t →
      (isBlack t → IsRB bh (ins x t)) ∧ NearlyRB bh (ins x t) := by
  induction t with
  | empty =>
    intro bh h
    have hbh : bh = 0 := h
    subst hbh
    refine ⟨fun _ => ?_, ?_⟩
    · exact ⟨trivial, trivial, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | node c l k r ihl ihr =>
    intro bh h
    cases c with
    | red =>
      rcases h with ⟨hl_blk, hr_blk, hl_rb, hr_rb⟩
      refine ⟨fun hcontra => False.elim hcontra, ?_⟩
      simp only [ins]
      split
      · have h1 : IsRB bh (ins x l) := (ihl bh hl_rb).1 hl_blk
        exact ⟨h1, hr_rb⟩
      · split
        · have h2 : IsRB bh (ins x r) := (ihr bh hr_rb).1 hr_blk
          exact ⟨hl_rb, h2⟩
        · exact ⟨hl_rb, hr_rb⟩
    | black =>
      rcases h with ⟨bh', rfl, hl_rb, hr_rb⟩
      have hmain : IsRB (bh' + 1) (ins x (.node .black l k r)) := by
        simp only [ins]
        split
        · exact balance_isRB_left (ihl bh' hl_rb).2 hr_rb
        · split
          · exact balance_isRB_right hl_rb (ihr bh' hr_rb).2
          · exact ⟨bh', rfl, hl_rb, hr_rb⟩
      exact ⟨fun _ => hmain, hmain.toNearlyRB⟩

theorem makeBlack_isBlack (t : RBTree) : isBlack (makeBlack t) := by
  cases t <;> trivial

theorem insert_isRB (x : Nat) (t : RBTree) (bh : Nat) (h : IsRB bh t) :
    isBlack (insert x t) ∧ (IsRB bh (insert x t) ∨ IsRB (bh + 1) (insert x t)) := by
  refine ⟨makeBlack_isBlack _, ?_⟩
  have hnear : NearlyRB bh (ins x t) := (ins_rb_aux x t bh h).2
  unfold insert
  cases h_ins : ins x t with
  | empty =>
    rw [h_ins] at hnear
    exact Or.inl hnear
  | node c l k r =>
    rw [h_ins] at hnear
    cases c with
    | black =>
      exact Or.inl hnear
    | red =>
      rcases hnear with ⟨hl_rb, hr_rb⟩
      exact Or.inr ⟨bh, rfl, hl_rb, hr_rb⟩

/-! ### Exponential Size Bound & Logarithmic Height Bound -/

/-- Every valid Red-Black tree of black-height `bh` has at least `2 ^ bh - 1` nodes. -/
theorem rb_size_bound (t : RBTree) :
    ∀ bh, IsRB bh t → 2 ^ bh ≤ size t + 1 := by
  induction t with
  | empty =>
    intro bh h
    have hbh : bh = 0 := h
    subst hbh
    simp [size]
  | node c l k r ihl ihr =>
    intro bh h
    cases c with
    | red =>
      rcases h with ⟨_, _, hl_rb, _⟩
      have h1 := ihl bh hl_rb
      simp only [size]
      omega
    | black =>
      rcases h with ⟨bh', rfl, hl_rb, hr_rb⟩
      have h1 := ihl bh' hl_rb
      have h2 := ihr bh' hr_rb
      simp only [size, Nat.pow_succ]
      omega

/-- Height of a Red-Black tree of black-height `bh` is at most `2 * bh` if black-rooted,
    and at most `2 * bh + 1` in general. -/
theorem rb_height_bound_aux (t : RBTree) :
    ∀ bh, IsRB bh t → (isBlack t → height t ≤ 2 * bh) ∧ height t ≤ 2 * bh + 1 := by
  induction t with
  | empty =>
    intro bh h
    have hbh : bh = 0 := h
    subst hbh
    simp [height]
  | node c l k r ihl ihr =>
    intro bh h
    cases c with
    | red =>
      rcases h with ⟨hl_blk, hr_blk, hl_rb, hr_rb⟩
      have h1 := (ihl bh hl_rb).1 hl_blk
      have h2 := (ihr bh hr_rb).1 hr_blk
      refine ⟨fun hc => False.elim hc, ?_⟩
      simp only [height]
      omega
    | black =>
      rcases h with ⟨bh', rfl, hl_rb, hr_rb⟩
      have h1 := (ihl bh' hl_rb).2
      have h2 := (ihr bh' hr_rb).2
      have hle : height (.node .black l k r) ≤ 2 * (bh' + 1) := by
        simp only [height]
        omega
      exact ⟨fun _ => hle, by omega⟩

theorem rb_height_le_two_bh_black {bh : Nat} {t : RBTree}
    (h : IsRB bh t) (hblk : isBlack t) : height t ≤ 2 * bh :=
  (rb_height_bound_aux t bh h).1 hblk

theorem rb_height_le_two_bh_plus_one {bh : Nat} {t : RBTree}
    (h : IsRB bh t) : height t ≤ 2 * bh + 1 :=
  (rb_height_bound_aux t bh h).2

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    omega

/-- **Logarithmic Height Bound**: For every valid Red-Black tree `t` of black-height `bh`,
    `2 ^ (height t / 2) ≤ size t + 1`, i.e., `height t ≤ 2 * log₂(size t + 1) + 1`
    (and `≤ 2 * log₂(size t + 1)` when black-rooted). -/
theorem rb_height_log_bound {bh : Nat} {t : RBTree} (h : IsRB bh t) :
    2 ^ (height t / 2) ≤ size t + 1 := by
  have h1 : height t ≤ 2 * bh + 1 := rb_height_le_two_bh_plus_one h
  have h2 : height t / 2 ≤ bh := by omega
  exact Nat.le_trans (pow2_mono h2) (rb_size_bound t bh h)

#print axioms mem_insert
#print axioms insert_isBST
#print axioms insert_isRB
#print axioms rb_size_bound
#print axioms rb_height_le_two_bh_black
#print axioms rb_height_log_bound

end Algorithms.RedBlackTreeHeight
