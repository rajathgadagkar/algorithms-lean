/-
  Theorem 65: Treap / Cartesian Tree — Split-Merge Invariants & Structural Uniqueness
  (Vuillemin 1980, Seidel–Aragon 1996)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.TreapCartesianTree

inductive Treap where
  | empty
  | node (l : Treap) (key : Nat) (prio : Nat) (r : Treap)
  deriving DecidableEq, Repr

def size : Treap → Nat
  | .empty => 0
  | .node l _ _ r => size l + size r + 1

/-- Exact `(key, prio)` pair membership. -/
def mem (k p : Nat) : Treap → Prop
  | .empty => False
  | .node l k' p' r => (k = k' ∧ p = p') ∨ mem k p l ∨ mem k p r

/-- Key membership (ignoring priority). -/
def memKey (k : Nat) (t : Treap) : Prop :=
  ∃ p, mem k p t

/-- Strict BST invariant on keys. -/
def IsBST : Treap → Prop
  | .empty => True
  | .node l k _ r =>
      (∀ k' p', mem k' p' l → k' < k) ∧
      (∀ k' p', mem k' p' r → k < k') ∧
      IsBST l ∧ IsBST r

/-- Strict min-heap invariant on priorities: every node has priority strictly smaller
    than all nodes in its left and right subtrees. -/
def IsMinHeap : Treap → Prop
  | .empty => True
  | .node l _ p r =>
      (∀ k' p', mem k' p' l → p < p') ∧
      (∀ k' p', mem k' p' r → p < p') ∧
      IsMinHeap l ∧ IsMinHeap r

/-- A valid Treap (Cartesian Tree) satisfies both `IsBST` on keys and `IsMinHeap` on priorities. -/
def IsTreap (t : Treap) : Prop :=
  IsBST t ∧ IsMinHeap t

/-- All nodes in `t` have distinct priorities (no two distinct keys share a priority). -/
def DistinctPrios (t : Treap) : Prop :=
  ∀ k₁ k₂ p, mem k₁ p t → mem k₂ p t → k₁ = k₂

/-! ### Split, Merge, Insert, and Delete -/

/-- Split `t` by key threshold `x` into `(L, R)` with keys `< x` in `L` and keys `≥ x` in `R`. -/
def split (x : Nat) : Treap → Treap × Treap
  | .empty => (.empty, .empty)
  | .node l k p r =>
      if k < x then
        let res := split x r
        (.node l k p res.1, res.2)
      else
        let res := split x l
        (res.1, .node res.2 k p r)

/-- Merge two treaps `t₁` and `t₂` (assuming all keys of `t₁` are strictly less than all keys of `t₂`). -/
def merge : Treap → Treap → Treap
  | .empty, t₂ => t₂
  | t₁, .empty => t₁
  | .node l₁ k₁ p₁ r₁, .node l₂ k₂ p₂ r₂ =>
      if p₁ < p₂ then
        .node l₁ k₁ p₁ (merge r₁ (.node l₂ k₂ p₂ r₂))
      else
        .node (merge (.node l₁ k₁ p₁ r₁) l₂) k₂ p₂ r₂
termination_by t₁ t₂ => size t₁ + size t₂
decreasing_by
  all_goals simp [size]; omega

/-- Insert `(x, p)` into treap `t` (replacing any existing entry with key `x`). -/
def insert (x p : Nat) (t : Treap) : Treap :=
  let s1 := split x t
  let s2 := split (x + 1) s1.2
  merge (merge s1.1 (.node .empty x p .empty)) s2.2

/-- Delete key `x` from treap `t`. -/
def delete (x : Nat) (t : Treap) : Treap :=
  let s1 := split x t
  let s2 := split (x + 1) s1.2
  merge s1.1 s2.2

/-! ### Theorem 1: Split Invariants & Exact Membership -/

theorem mem_split_left {x : Nat} {t : Treap} (hbst : IsBST t) (k' p' : Nat) :
    mem k' p' (split x t).1 ↔ mem k' p' t ∧ k' < x := by
  induction t with
  | empty =>
    simp [split, mem]
  | node l k p r ihl ihr =>
    rcases hbst with ⟨hl, hr, hbl, hbr⟩
    simp only [split]
    split
    · rename_i hkx
      simp only [mem, ihr hbr]
      constructor
      · intro h
        rcases h with ⟨rfl, rfl⟩ | hml | ⟨hmr, hlt⟩
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hkx⟩
        · exact ⟨Or.inr (Or.inl hml), Nat.lt_trans (hl k' p' hml) hkx⟩
        · exact ⟨Or.inr (Or.inr hmr), hlt⟩
      · intro ⟨hm, hlt⟩
        rcases hm with ⟨rfl, rfl⟩ | hml | hmr
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl hml)
        · exact Or.inr (Or.inr ⟨hmr, hlt⟩)
    · rename_i hge
      rw [ihl hbl]
      simp only [mem]
      constructor
      · intro ⟨hml, hlt⟩
        exact ⟨Or.inr (Or.inl hml), hlt⟩
      · intro ⟨hm, hlt⟩
        rcases hm with ⟨rfl, rfl⟩ | hml | hmr
        · omega
        · exact ⟨hml, hlt⟩
        · have := hr k' p' hmr; omega

theorem mem_split_right {x : Nat} {t : Treap} (hbst : IsBST t) (k' p' : Nat) :
    mem k' p' (split x t).2 ↔ mem k' p' t ∧ x ≤ k' := by
  induction t with
  | empty =>
    simp [split, mem]
  | node l k p r ihl ihr =>
    rcases hbst with ⟨hl, hr, hbl, hbr⟩
    simp only [split]
    split
    · rename_i hkx
      rw [ihr hbr]
      simp only [mem]
      constructor
      · intro ⟨hmr, hge⟩
        exact ⟨Or.inr (Or.inr hmr), hge⟩
      · intro ⟨hm, hge⟩
        rcases hm with ⟨rfl, rfl⟩ | hml | hmr
        · omega
        · have := hl k' p' hml; omega
        · exact ⟨hmr, hge⟩
    · rename_i hxk
      simp only [mem, ihl hbl]
      constructor
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨hml, hge⟩ | hmr
        · exact ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩
        · exact ⟨Or.inr (Or.inl hml), hge⟩
        · have := hr k' p' hmr
          exact ⟨Or.inr (Or.inr hmr), by omega⟩
      · intro ⟨hm, hge⟩
        rcases hm with ⟨rfl, rfl⟩ | hml | hmr
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hml, hge⟩)
        · exact Or.inr (Or.inr hmr)

theorem split_isBST {x : Nat} {t : Treap} (hbst : IsBST t) :
    IsBST (split x t).1 ∧ IsBST (split x t).2 := by
  induction t with
  | empty =>
    simp [split, IsBST]
  | node l k p r ihl ihr =>
    rcases hbst with ⟨hl, hr, hbl, hbr⟩
    rcases ihl hbl with ⟨hll, hlr⟩
    rcases ihr hbr with ⟨hrl, hrr⟩
    simp only [split]
    split
    · refine ⟨⟨hl, ?_, hbl, hrl⟩, hrr⟩
      intro k' p' hm
      rw [mem_split_left hbr] at hm
      exact hr k' p' hm.1
    · refine ⟨hll, ⟨?_, hr, hlr, hbr⟩⟩
      intro k' p' hm
      rw [mem_split_right hbl] at hm
      exact hl k' p' hm.1

theorem split_isMinHeap {x : Nat} {t : Treap} (hbst : IsBST t) (hheap : IsMinHeap t) :
    IsMinHeap (split x t).1 ∧ IsMinHeap (split x t).2 := by
  induction t with
  | empty =>
    simp [split, IsMinHeap]
  | node l k p r ihl ihr =>
    rcases hbst with ⟨_, _, hbl, hbr⟩
    rcases hheap with ⟨hlp, hrp, hhl, hhr⟩
    rcases ihl hbl hhl with ⟨hll, hlr⟩
    rcases ihr hbr hhr with ⟨hrl, hrr⟩
    simp only [split]
    split
    · refine ⟨⟨hlp, ?_, hhl, hrl⟩, hrr⟩
      intro k' p' hm
      rw [mem_split_left hbr] at hm
      exact hrp k' p' hm.1
    · refine ⟨hll, ⟨?_, hrp, hlr, hhr⟩⟩
      intro k' p' hm
      rw [mem_split_right hbl] at hm
      exact hlp k' p' hm.1

/-- `split` preserves `IsTreap` on both resulting halves. -/
theorem split_isTreap {x : Nat} {t : Treap} (ht : IsTreap t) :
    IsTreap (split x t).1 ∧ IsTreap (split x t).2 :=
  ⟨⟨(split_isBST ht.1).1, (split_isMinHeap ht.1 ht.2).1⟩,
   ⟨(split_isBST ht.1).2, (split_isMinHeap ht.1 ht.2).2⟩⟩

/-! ### Theorem 1 (cont.): Merge Invariants & Exact Membership -/

theorem mem_merge (k p : Nat) (t₁ t₂ : Treap) :
    mem k p (merge t₁ t₂) ↔ mem k p t₁ ∨ mem k p t₂ := by
  fun_induction merge t₁ t₂ with
  | case1 t₂ =>
    simp [mem]
  | case2 t₁ =>
    simp [mem]
  | case3 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hlt ih =>
    simp only [mem, ih]
    grind
  | case4 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hge ih =>
    simp only [mem, ih]
    grind

theorem merge_isBST {t₁ t₂ : Treap} (hb₁ : IsBST t₁) (hb₂ : IsBST t₂)
    (hsep : ∀ k₁ p₁ k₂ p₂, mem k₁ p₁ t₁ → mem k₂ p₂ t₂ → k₁ < k₂) :
    IsBST (merge t₁ t₂) := by
  fun_induction merge t₁ t₂ with
  | case1 t₂ => exact hb₂
  | case2 t₁ => exact hb₁
  | case3 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hlt ih =>
    rcases hb₁ with ⟨hl₁, hr₁, hbl₁, hbr₁⟩
    refine ⟨hl₁, ?_, hbl₁, ih hbr₁ hb₂ ?_⟩
    · intro k' p' hm
      rw [mem_merge] at hm
      rcases hm with hmr | hm₂
      · exact hr₁ k' p' hmr
      · exact hsep k₁ p₁ k' p' (Or.inl ⟨rfl, rfl⟩) hm₂
    · intro k₁' p₁' k₂' p₂' hm₁ hm₂
      exact hsep k₁' p₁' k₂' p₂' (Or.inr (Or.inr hm₁)) hm₂
  | case4 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hge ih =>
    rcases hb₂ with ⟨hl₂, hr₂, hbl₂, hbr₂⟩
    refine ⟨?_, hr₂, ih hb₁ hbl₂ ?_, hbr₂⟩
    · intro k' p' hm
      rw [mem_merge] at hm
      rcases hm with hm₁ | hml
      · exact hsep k' p' k₂ p₂ hm₁ (Or.inl ⟨rfl, rfl⟩)
      · exact hl₂ k' p' hml
    · intro k₁' p₁' k₂' p₂' hm₁ hm₂
      exact hsep k₁' p₁' k₂' p₂' hm₁ (Or.inr (Or.inl hm₂))

theorem merge_isMinHeap {t₁ t₂ : Treap} (hh₁ : IsMinHeap t₁) (hh₂ : IsMinHeap t₂)
    (hdisj : ∀ k₁ p₁ k₂ p₂, mem k₁ p₁ t₁ → mem k₂ p₂ t₂ → p₁ ≠ p₂) :
    IsMinHeap (merge t₁ t₂) := by
  fun_induction merge t₁ t₂ with
  | case1 t₂ => exact hh₂
  | case2 t₁ => exact hh₁
  | case3 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hlt ih =>
    rcases hh₁ with ⟨hlp₁, hrp₁, hhl₁, hhr₁⟩
    rcases hh₂ with ⟨hlp₂, hrp₂, hhl₂, hhr₂⟩
    refine ⟨hlp₁, ?_, hhl₁, ih hhr₁ ⟨hlp₂, hrp₂, hhl₂, hhr₂⟩ ?_⟩
    · intro k' p' hm
      rw [mem_merge] at hm
      rcases hm with hmr | hm₂
      · exact hrp₁ k' p' hmr
      · rcases hm₂ with ⟨rfl, rfl⟩ | hml₂ | hmr₂
        · exact hlt
        · exact Nat.lt_trans hlt (hlp₂ k' p' hml₂)
        · exact Nat.lt_trans hlt (hrp₂ k' p' hmr₂)
    · intro k₁' p₁' k₂' p₂' hm₁ hm₂
      exact hdisj k₁' p₁' k₂' p₂' (Or.inr (Or.inr hm₁)) hm₂
  | case4 l₁ k₁ p₁ r₁ l₂ k₂ p₂ r₂ hge ih =>
    rcases hh₁ with ⟨hlp₁, hrp₁, hhl₁, hhr₁⟩
    rcases hh₂ with ⟨hlp₂, hrp₂, hhl₂, hhr₂⟩
    have hne : p₁ ≠ p₂ := hdisj k₁ p₁ k₂ p₂ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hlt2 : p₂ < p₁ := by omega
    refine ⟨?_, hrp₂, ih ⟨hlp₁, hrp₁, hhl₁, hhr₁⟩ hhl₂ ?_, hhr₂⟩
    · intro k' p' hm
      rw [mem_merge] at hm
      rcases hm with hm₁ | hml₂
      · rcases hm₁ with ⟨rfl, rfl⟩ | hml₁ | hmr₁
        · exact hlt2
        · exact Nat.lt_trans hlt2 (hlp₁ k' p' hml₁)
        · exact Nat.lt_trans hlt2 (hrp₁ k' p' hmr₁)
      · exact hlp₂ k' p' hml₂
    · intro k₁' p₁' k₂' p₂' hm₁ hm₂
      exact hdisj k₁' p₁' k₂' p₂' hm₁ (Or.inr (Or.inl hm₂))

/-- `merge` preserves `IsTreap` when keys are strictly separated and priorities are disjoint. -/
theorem merge_isTreap {t₁ t₂ : Treap} (ht₁ : IsTreap t₁) (ht₂ : IsTreap t₂)
    (hsep : ∀ k₁ p₁ k₂ p₂, mem k₁ p₁ t₁ → mem k₂ p₂ t₂ → k₁ < k₂)
    (hdisj : ∀ k₁ p₁ k₂ p₂, mem k₁ p₁ t₁ → mem k₂ p₂ t₂ → p₁ ≠ p₂) :
    IsTreap (merge t₁ t₂) :=
  ⟨merge_isBST ht₁.1 ht₂.1 hsep, merge_isMinHeap ht₁.2 ht₂.2 hdisj⟩

/-! ### Theorem 2: Insert & Delete Invariants and Dictionary Semantics -/

theorem mem_insert {x p : Nat} {t : Treap} (hbst : IsBST t) (k' p' : Nat) :
    mem k' p' (insert x p t) ↔ (k' = x ∧ p' = p) ∨ (k' ≠ x ∧ mem k' p' t) := by
  unfold insert
  have hb_r : IsBST (split x t).2 := (split_isBST hbst).2
  rw [mem_merge, mem_merge, mem_split_left hbst, mem_split_right hb_r, mem_split_right hbst]
  simp only [mem, or_false]
  constructor
  · intro h
    rcases h with (⟨hm, hlt⟩ | ⟨rfl, rfl⟩) | ⟨⟨hm, _⟩, hgt⟩
    · exact Or.inr ⟨by omega, hm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by omega, hm⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · cases Nat.lt_or_ge k' x with
      | inl hlt => exact Or.inl (Or.inl ⟨hm, hlt⟩)
      | inr hge => exact Or.inr ⟨⟨hm, hge⟩, by omega⟩

theorem memKey_insert {x p : Nat} {t : Treap} (hbst : IsBST t) (k' : Nat) :
    memKey k' (insert x p t) ↔ k' = x ∨ memKey k' t := by
  unfold memKey
  constructor
  · intro ⟨p', hp'⟩
    rw [mem_insert hbst] at hp'
    rcases hp' with ⟨rfl, _⟩ | ⟨_, hm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p', hm⟩
  · intro h
    rcases h with rfl | ⟨p', hp'⟩
    · exact ⟨p, (mem_insert hbst k' p).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases hkx : k' = x
      · subst hkx
        exact ⟨p, (mem_insert hbst k' p).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨p', (mem_insert hbst k' p').mpr (Or.inr ⟨hkx, hp'⟩)⟩

theorem insert_isTreap {x p : Nat} {t : Treap}
    (ht : IsTreap t) (hdp : DistinctPrios t) (hfresh : ∀ k', ¬ mem k' p t) :
    IsTreap (insert x p t) ∧ DistinctPrios (insert x p t) := by
  unfold insert
  have hs1 := split_isTreap (x := x) ht
  have hs2 := split_isTreap (x := x + 1) hs1.2
  have hsingle : IsTreap (.node .empty x p .empty) := by
    refine ⟨⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, trivial, trivial⟩,
            ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, trivial, trivial⟩⟩
  have hm1 : IsTreap (merge (split x t).1 (.node .empty x p .empty)) := by
    apply merge_isTreap hs1.1 hsingle
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂
      rw [mem_split_left ht.1] at hm₁
      simp only [mem, or_false] at hm₂
      rcases hm₂ with ⟨rfl, rfl⟩
      exact hm₁.2
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂ heq
      rw [mem_split_left ht.1] at hm₁
      simp only [mem, or_false] at hm₂
      rcases hm₂ with ⟨rfl, rfl⟩
      subst heq
      exact hfresh k₁ hm₁.1
  have hm2 : IsTreap (merge (merge (split x t).1 (.node .empty x p .empty)) (split (x + 1) (split x t).2).2) := by
    apply merge_isTreap hm1 hs2.2
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂
      rw [mem_merge, mem_split_left ht.1] at hm₁
      rw [mem_split_right hs1.2.1, mem_split_right ht.1] at hm₂
      simp only [mem, or_false] at hm₁
      rcases hm₁ with ⟨_, hlt⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂ heq
      subst heq
      rw [mem_merge, mem_split_left ht.1] at hm₁
      rw [mem_split_right hs1.2.1, mem_split_right ht.1] at hm₂
      simp only [mem, or_false] at hm₁
      rcases hm₁ with ⟨hm₁, hlt⟩ | ⟨rfl, rfl⟩
      · have heqk := hdp k₁ k₂ p₁ hm₁ hm₂.1.1
        omega
      · exact hfresh k₂ hm₂.1.1
  refine ⟨hm2, ?_⟩
  intro k₁ k₂ q h1 h2
  have h1' : mem k₁ q (insert x p t) := h1
  have h2' : mem k₂ q (insert x p t) := h2
  rw [mem_insert ht.1] at h1' h2'
  rcases h1' with ⟨rfl, rfl⟩ | ⟨_, hm1'⟩
  · rcases h2' with ⟨rfl, _⟩ | ⟨_, hm2'⟩
    · rfl
    · exact absurd hm2' (hfresh k₂)
  · rcases h2' with ⟨rfl, rfl⟩ | ⟨_, hm2'⟩
    · exact absurd hm1' (hfresh k₁)
    · exact hdp k₁ k₂ q hm1' hm2'

theorem mem_delete {x : Nat} {t : Treap} (hbst : IsBST t) (k' p' : Nat) :
    mem k' p' (delete x t) ↔ k' ≠ x ∧ mem k' p' t := by
  unfold delete
  have hb_r : IsBST (split x t).2 := (split_isBST hbst).2
  rw [mem_merge, mem_split_left hbst, mem_split_right hb_r, mem_split_right hbst]
  constructor
  · intro h
    rcases h with ⟨hm, hlt⟩ | ⟨⟨hm, _⟩, hgt⟩
    · exact ⟨by omega, hm⟩
    · exact ⟨by omega, hm⟩
  · intro ⟨hne, hm⟩
    cases Nat.lt_or_ge k' x with
    | inl hlt => exact Or.inl ⟨hm, hlt⟩
    | inr hge => exact Or.inr ⟨⟨hm, hge⟩, by omega⟩

theorem memKey_delete {x : Nat} {t : Treap} (hbst : IsBST t) (k' : Nat) :
    memKey k' (delete x t) ↔ k' ≠ x ∧ memKey k' t := by
  unfold memKey
  constructor
  · intro ⟨p', hp'⟩
    rw [mem_delete hbst] at hp'
    exact ⟨hp'.1, p', hp'.2⟩
  · intro ⟨hne, p', hp'⟩
    exact ⟨p', (mem_delete hbst k' p').mpr ⟨hne, hp'⟩⟩

theorem delete_isTreap {x : Nat} {t : Treap}
    (ht : IsTreap t) (hdp : DistinctPrios t) :
    IsTreap (delete x t) ∧ DistinctPrios (delete x t) := by
  unfold delete
  have hs1 := split_isTreap (x := x) ht
  have hs2 := split_isTreap (x := x + 1) hs1.2
  have hm : IsTreap (merge (split x t).1 (split (x + 1) (split x t).2).2) := by
    apply merge_isTreap hs1.1 hs2.2
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂
      rw [mem_split_left ht.1] at hm₁
      rw [mem_split_right hs1.2.1, mem_split_right ht.1] at hm₂
      omega
    · intro k₁ p₁ k₂ p₂ hm₁ hm₂ heq
      subst heq
      rw [mem_split_left ht.1] at hm₁
      rw [mem_split_right hs1.2.1, mem_split_right ht.1] at hm₂
      have heqk := hdp k₁ k₂ p₁ hm₁.1 hm₂.1.1
      omega
  refine ⟨hm, ?_⟩
  intro k₁ k₂ q h1 h2
  have h1' : mem k₁ q (delete x t) := h1
  have h2' : mem k₂ q (delete x t) := h2
  rw [mem_delete ht.1] at h1' h2'
  exact hdp k₁ k₂ q h1'.2 h2'.2

/-! ### Theorem 3: Cartesian Tree Structural Uniqueness -/

/-- **Cartesian Tree Uniqueness Theorem**: Two valid Treaps (strict BST on keys and
    strict min-heap on priorities) storing the exact same set of `(key, prio)` pairs
    are structurally identical (`t₁ = t₂`). -/
theorem cartesian_tree_unique {t₁ t₂ : Treap}
    (ht₁ : IsTreap t₁) (ht₂ : IsTreap t₂)
    (hmem : ∀ k p, mem k p t₁ ↔ mem k p t₂) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | empty =>
    cases t₂ with
    | empty => rfl
    | node l₂ k₂ p₂ r₂ =>
      have h := (hmem k₂ p₂).mpr (Or.inl ⟨rfl, rfl⟩)
      exact False.elim h
  | node l₁ k₁ p₁ r₁ ihl ihr =>
    cases t₂ with
    | empty =>
      have h := (hmem k₁ p₁).mp (Or.inl ⟨rfl, rfl⟩)
      exact False.elim h
    | node l₂ k₂ p₂ r₂ =>
      rcases ht₁ with ⟨⟨hl₁, hr₁, hbl₁, hbr₁⟩, ⟨hlp₁, hrp₁, hhl₁, hhr₁⟩⟩
      rcases ht₂ with ⟨⟨hl₂, hr₂, hbl₂, hbr₂⟩, ⟨hlp₂, hrp₂, hhl₂, hhr₂⟩⟩
      -- Show root (k₁, p₁) = (k₂, p₂) by strict min-heap minimality
      have h1_in_2 : mem k₁ p₁ (.node l₂ k₂ p₂ r₂) := (hmem k₁ p₁).mp (Or.inl ⟨rfl, rfl⟩)
      have h2_in_1 : mem k₂ p₂ (.node l₁ k₁ p₁ r₁) := (hmem k₂ p₂).mpr (Or.inl ⟨rfl, rfl⟩)
      have hp_le1 : (k₁ = k₂ ∧ p₁ = p₂) ∨ p₂ < p₁ := by
        rcases h1_in_2 with heq | hl | hr
        · exact Or.inl heq
        · exact Or.inr (hlp₂ k₁ p₁ hl)
        · exact Or.inr (hrp₂ k₁ p₁ hr)
      have hp_le2 : (k₂ = k₁ ∧ p₂ = p₁) ∨ p₁ < p₂ := by
        rcases h2_in_1 with heq | hl | hr
        · exact Or.inl heq
        · exact Or.inr (hlp₁ k₂ p₂ hl)
        · exact Or.inr (hrp₁ k₂ p₂ hr)
      have hroot : k₁ = k₂ ∧ p₁ = p₂ := by
        rcases hp_le1 with h | hlt1
        · exact h
        · rcases hp_le2 with ⟨hk, hp⟩ | hlt2
          · exact ⟨hk.symm, hp.symm⟩
          · omega
      rcases hroot with ⟨rfl, rfl⟩
      -- Now left subtrees have identical membership (all elements with key < k₁)
      have hmem_l : ∀ k p, mem k p l₁ ↔ mem k p l₂ := by
        intro k p
        constructor
        · intro h
          have hk : k < k₁ := hl₁ k p h
          have h2 := (hmem k p).mp (Or.inr (Or.inl h))
          rcases h2 with ⟨rfl, _⟩ | hl | hr
          · omega
          · exact hl
          · have := hr₂ k p hr; omega
        · intro h
          have hk : k < k₁ := hl₂ k p h
          have h1 := (hmem k p).mpr (Or.inr (Or.inl h))
          rcases h1 with ⟨rfl, _⟩ | hl | hr
          · omega
          · exact hl
          · have := hr₁ k p hr; omega
      -- Right subtrees have identical membership (all elements with key > k₁)
      have hmem_r : ∀ k p, mem k p r₁ ↔ mem k p r₂ := by
        intro k p
        constructor
        · intro h
          have hk : k₁ < k := hr₁ k p h
          have h2 := (hmem k p).mp (Or.inr (Or.inr h))
          rcases h2 with ⟨rfl, _⟩ | hl | hr
          · omega
          · have := hl₂ k p hl; omega
          · exact hr
        · intro h
          have hk : k₁ < k := hr₂ k p h
          have h1 := (hmem k p).mpr (Or.inr (Or.inr h))
          rcases h1 with ⟨rfl, _⟩ | hl | hr
          · omega
          · have := hl₁ k p hl; omega
          · exact hr
      have heql : l₁ = l₂ := ihl ⟨hbl₁, hhl₁⟩ ⟨hbl₂, hhl₂⟩ hmem_l
      have heqr : r₁ = r₂ := ihr ⟨hbr₁, hhr₁⟩ ⟨hbr₂, hhr₂⟩ hmem_r
      subst heql; subst heqr; rfl

#print axioms mem_split_left
#print axioms mem_split_right
#print axioms split_isTreap
#print axioms mem_merge
#print axioms merge_isTreap
#print axioms mem_insert
#print axioms insert_isTreap
#print axioms mem_delete
#print axioms delete_isTreap
#print axioms cartesian_tree_unique

end Algorithms.TreapCartesianTree
