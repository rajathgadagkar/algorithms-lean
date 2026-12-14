/-
  Huffman Coding: Prefix-Free Optimality & Kraft's Inequality
  (Kraft 1949, Huffman 1952)
  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.HuffmanCoding

/-! ### Part 1: Prefix-Free Trees & Kraft's Inequality (Kraft 1949) -/

/-- A general binary prefix-free code tree (allowing unused branches). -/
inductive PrefixTree (α : Type) where
  | empty : PrefixTree α
  | leaf (sym : α) : PrefixTree α
  | node (left right : PrefixTree α) : PrefixTree α

/-- Maximum leaf depth of a `PrefixTree`. -/
def PrefixTree.maxDepth {α : Type} : PrefixTree α → Nat
  | .empty => 0
  | .leaf _ => 0
  | .node l r => 1 + max l.maxDepth r.maxDepth

/-- Scaled Kraft sum `∑_{leaf} 2^(D - depth(leaf))` starting at current depth `d`. -/
def PrefixTree.kraftSumAux {α : Type} (D d : Nat) : PrefixTree α → Nat
  | .empty => 0
  | .leaf _ => 2 ^ (D - d)
  | .node l r => l.kraftSumAux D (d + 1) + r.kraftSumAux D (d + 1)

/-- Scaled Kraft sum from the root: `∑_{leaf} 2^(D - depth(leaf))`. -/
def PrefixTree.kraftSum {α : Type} (D : Nat) (t : PrefixTree α) : Nat :=
  t.kraftSumAux D 0

theorem PrefixTree.kraftSumAux_le {α : Type} (D : Nat) :
    ∀ (t : PrefixTree α) (d : Nat), d + t.maxDepth ≤ D → t.kraftSumAux D d ≤ 2 ^ (D - d) := by
  intro t
  induction t with
  | empty =>
    intro d _
    simp [PrefixTree.kraftSumAux]
  | leaf _ =>
    intro d _
    simp [PrefixTree.kraftSumAux]
  | node l r ihl ihr =>
    intro d hD
    simp only [PrefixTree.maxDepth] at hD
    have hl : (d + 1) + l.maxDepth ≤ D := by omega
    have hr : (d + 1) + r.maxDepth ≤ D := by omega
    have h1 := ihl (d + 1) hl
    have h2 := ihr (d + 1) hr
    have hpow : 2 ^ (D - (d + 1)) + 2 ^ (D - (d + 1)) = 2 ^ (D - d) := by
      have hsub : D - d = (D - (d + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
    simp only [PrefixTree.kraftSumAux]
    omega

/-- **Kraft's Inequality (Kraft 1949)**:
    For every binary prefix-free code tree `t` and every `D ≥ t.maxDepth`,
    `∑_{leaf} 2^(D - depth(leaf)) ≤ 2^D` (equivalent to `∑ 2^(-depth(leaf)) ≤ 1`). -/
theorem kraft_inequality {α : Type} (t : PrefixTree α) (D : Nat) (hD : t.maxDepth ≤ D) :
    t.kraftSum D ≤ 2 ^ D := by
  simpa [PrefixTree.kraftSum] using PrefixTree.kraftSumAux_le D t 0 (by omega)

/-! ### Part 2: Full Binary Code Trees, Kraft's Equality, and Weighted Path Length -/

/-- A full binary code tree whose leaves carry symbol frequencies (weights). -/
inductive CodeTree where
  | leaf (w : Nat) : CodeTree
  | node (left right : CodeTree) : CodeTree
deriving DecidableEq

/-- Height (maximum leaf depth) of a full binary code tree. -/
def CodeTree.height : CodeTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

/-- Scaled Kraft sum for a full binary code tree starting at depth `d`. -/
def CodeTree.kraftSumAux (D d : Nat) : CodeTree → Nat
  | .leaf _ => 2 ^ (D - d)
  | .node l r => l.kraftSumAux D (d + 1) + r.kraftSumAux D (d + 1)

/-- Scaled Kraft sum from the root for a full binary code tree. -/
def CodeTree.kraftSum (D : Nat) (t : CodeTree) : Nat :=
  t.kraftSumAux D 0

theorem CodeTree.kraftSumAux_eq (D : Nat) :
    ∀ (t : CodeTree) (d : Nat), d + t.height ≤ D → t.kraftSumAux D d = 2 ^ (D - d) := by
  intro t
  induction t with
  | leaf _ =>
    intro d _
    simp [CodeTree.kraftSumAux]
  | node l r ihl ihr =>
    intro d hD
    simp only [CodeTree.height] at hD
    have hl : (d + 1) + l.height ≤ D := by omega
    have hr : (d + 1) + r.height ≤ D := by omega
    have h1 := ihl (d + 1) hl
    have h2 := ihr (d + 1) hr
    have hpow : 2 ^ (D - (d + 1)) + 2 ^ (D - (d + 1)) = 2 ^ (D - d) := by
      have hsub : D - d = (D - (d + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
    simp only [CodeTree.kraftSumAux, h1, h2, hpow]

/-- **Kraft's Equality for Full Binary Code Trees**:
    Every full binary code tree satisfies Kraft's inequality with exact equality:
    `∑_{leaf} 2^(D - depth(leaf)) = 2^D`. -/
theorem kraft_equality_full_tree (t : CodeTree) (D : Nat) (hD : t.height ≤ D) :
    t.kraftSum D = 2 ^ D := by
  simpa [CodeTree.kraftSum] using CodeTree.kraftSumAux_eq D t 0 (by omega)

/-- Total frequency weight of all leaves in a `CodeTree`. -/
def CodeTree.weight : CodeTree → Nat
  | .leaf w => w
  | .node l r => l.weight + r.weight

/-- Weighted External Path Length (WPL): `∑_{leaf} weight(leaf) * depth(leaf)`. -/
def CodeTree.wpl : CodeTree → Nat
  | .leaf _ => 0
  | .node l r => l.wpl + r.wpl + l.weight + r.weight

/-- Explicit depth-weighted sum `∑_{leaf} w * (d + depth(leaf))`. -/
def CodeTree.wplAtDepth (d : Nat) : CodeTree → Nat
  | .leaf w => w * d
  | .node l r => l.wplAtDepth (d + 1) + r.wplAtDepth (d + 1)

theorem CodeTree.wplAtDepth_eq (t : CodeTree) (d : Nat) :
    t.wplAtDepth d = t.wpl + t.weight * d := by
  induction t generalizing d with
  | leaf w => simp [CodeTree.wplAtDepth, CodeTree.wpl, CodeTree.weight]
  | node l r ihl ihr =>
    simp only [CodeTree.wplAtDepth, CodeTree.wpl, CodeTree.weight]
    rw [ihl (d + 1), ihr (d + 1)]
    have h1 : l.weight * (d + 1) = l.weight * d + l.weight := Nat.mul_succ _ _
    have h2 : r.weight * (d + 1) = r.weight * d + r.weight := Nat.mul_succ _ _
    have h3 : (l.weight + r.weight) * d = l.weight * d + r.weight * d := Nat.add_mul _ _ _
    omega

/-- Equivalence of recursive `wpl` and explicit `∑ w_i * depth(i)`. -/
theorem CodeTree.wplAtDepth_zero (t : CodeTree) : t.wplAtDepth 0 = t.wpl := by
  rw [CodeTree.wplAtDepth_eq]
  simp

/-- List of leaf weights in a `CodeTree`. -/
def CodeTree.leaves : CodeTree → List Nat
  | .leaf w => [w]
  | .node l r => l.leaves ++ r.leaves

/-- Two lists of weights represent the same multiset iff every weight has the same count. -/
def SameMultiset (xs ys : List Nat) : Prop :=
  ∀ z : Nat, xs.count z = ys.count z

theorem sameMultiset_refl (xs : List Nat) : SameMultiset xs xs := fun _ => rfl

theorem sameMultiset_symm {xs ys : List Nat} (h : SameMultiset xs ys) : SameMultiset ys xs :=
  fun z => (h z).symm

theorem sameMultiset_trans {xs ys zs : List Nat}
    (h1 : SameMultiset xs ys) (h2 : SameMultiset ys zs) : SameMultiset xs zs :=
  fun z => Eq.trans (h1 z) (h2 z)

/-! ### Part 3: Paths, Leaf Swaps, and the Sibling Exchange Lemma -/

/-- A binary path from the root (`false` = left, `true` = right). -/
abbrev Path := List Bool

/-- Look up the subtree at path `p`. -/
def CodeTree.getAt : CodeTree → Path → Option CodeTree
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node l _, false :: p => l.getAt p
  | .node _ r, true :: p => r.getAt p

/-- Replace the subtree at path `p` with `sub`. -/
def CodeTree.setAt : CodeTree → Path → CodeTree → CodeTree
  | _, [], sub => sub
  | .leaf w, _ :: _, _ => .leaf w
  | .node l r, false :: p, sub => .node (l.setAt p sub) r
  | .node l r, true :: p, sub => .node l (r.setAt p sub)

theorem CodeTree.getAt_leaf_depth_le (t : CodeTree) (p : Path) (w : Nat)
    (h : t.getAt p = some (.leaf w)) : p.length ≤ t.height := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil => simp [CodeTree.height]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have := ihl p' h
        simp only [CodeTree.height, List.length_cons]
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have := ihr p' h
        simp only [CodeTree.height, List.length_cons]
        omega

theorem CodeTree.setAt_leaf_height (t : CodeTree) (p : Path) (old new : Nat)
    (h : t.getAt p = some (.leaf old)) :
    (t.setAt p (.leaf new)).height = t.height := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil => simp [CodeTree.setAt, CodeTree.height]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.height, ihl p' h]
      | true =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.height, ihr p' h]

theorem CodeTree.setAt_leaf_weight (t : CodeTree) (p : Path) (old new : Nat)
    (h : t.getAt p = some (.leaf old)) :
    (t.setAt p (.leaf new)).weight + old = t.weight + new := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.leaf.injEq] at h
      subst h
      simp [CodeTree.setAt, CodeTree.weight, Nat.add_comm]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have := ihl p' h
        simp only [CodeTree.setAt, CodeTree.weight]
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have := ihr p' h
        simp only [CodeTree.setAt, CodeTree.weight]
        omega

theorem CodeTree.setAt_leaf_wpl (t : CodeTree) (p : Path) (old new : Nat)
    (h : t.getAt p = some (.leaf old)) :
    (t.setAt p (.leaf new)).wpl + old * p.length = t.wpl + new * p.length := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp [CodeTree.setAt, CodeTree.wpl]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have hwpl := ihl p' h
        have hwt := CodeTree.setAt_leaf_weight l p' old new h
        simp only [CodeTree.setAt, CodeTree.wpl, List.length_cons]
        have h1 : old * (p'.length + 1) = old * p'.length + old := Nat.mul_succ _ _
        have h2 : new * (p'.length + 1) = new * p'.length + new := Nat.mul_succ _ _
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have hwpl := ihr p' h
        have hwt := CodeTree.setAt_leaf_weight r p' old new h
        simp only [CodeTree.setAt, CodeTree.wpl, List.length_cons]
        have h1 : old * (p'.length + 1) = old * p'.length + old := Nat.mul_succ _ _
        have h2 : new * (p'.length + 1) = new * p'.length + new := Nat.mul_succ _ _
        omega

theorem CodeTree.setAt_leaf_count (t : CodeTree) (p : Path) (old new z : Nat)
    (h : t.getAt p = some (.leaf old)) :
    (t.setAt p (.leaf new)).leaves.count z + (if old == z then 1 else 0) =
      t.leaves.count z + (if new == z then 1 else 0) := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.leaf.injEq] at h
      subst h
      simp [CodeTree.setAt, CodeTree.leaves, List.count_cons, Nat.add_comm]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have := ihl p' h
        simp only [CodeTree.setAt, CodeTree.leaves, List.count_append]
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have := ihr p' h
        simp only [CodeTree.setAt, CodeTree.leaves, List.count_append]
        omega

theorem CodeTree.getAt_setAt_self (t : CodeTree) (p : Path) (u sub : CodeTree)
    (h : t.getAt p = some u) : (t.setAt p sub).getAt p = some sub := by
  induction t generalizing p with
  | leaf w =>
    cases p with
    | nil => simp [CodeTree.setAt, CodeTree.getAt]
    | cons _ _ => simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.setAt, CodeTree.getAt]
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.getAt, ihl p' h]
      | true =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.getAt, ihr p' h]

theorem CodeTree.getAt_setAt_ne (t : CodeTree) (p q : Path) (w1 w2 : Nat) (sub : CodeTree)
    (hp : t.getAt p = some (.leaf w1)) (hq : t.getAt q = some (.leaf w2)) (hne : p ≠ q) :
    (t.setAt p sub).getAt q = some (.leaf w2) := by
  induction t generalizing p q with
  | leaf w =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [CodeTree.getAt] at hq
    | cons _ _ => simp [CodeTree.getAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at hp
    | cons bp p' =>
      cases q with
      | nil => simp [CodeTree.getAt] at hq
      | cons bq q' =>
        cases bp <;> cases bq
        · simp only [CodeTree.getAt] at hp hq
          have hne' : p' ≠ q' := fun h => hne (by rw [h])
          simp only [CodeTree.setAt, CodeTree.getAt]
          exact ihl p' q' hp hq hne'
        · simp only [CodeTree.getAt] at hq
          simp only [CodeTree.setAt, CodeTree.getAt, hq]
        · simp only [CodeTree.getAt] at hq
          simp only [CodeTree.setAt, CodeTree.getAt, hq]
        · simp only [CodeTree.getAt] at hp hq
          have hne' : p' ≠ q' := fun h => hne (by rw [h])
          simp only [CodeTree.setAt, CodeTree.getAt]
          exact ihr p' q' hp hq hne'

/-- Swap two leaves at paths `p` and `q` (no-op if `p = q`). -/
def CodeTree.swapLeaves (t : CodeTree) (p q : Path) (wp wq : Nat) : CodeTree :=
  if p = q then t else (t.setAt p (.leaf wq)).setAt q (.leaf wp)

theorem CodeTree.swapLeaves_props (t : CodeTree) (p q : Path) (wp wq : Nat)
    (hp : t.getAt p = some (.leaf wp)) (hq : t.getAt q = some (.leaf wq))
    (hle_w : wq ≤ wp) (hle_d : q.length ≤ p.length) :
    let t' := t.swapLeaves p q wp wq
    t'.height = t.height ∧
    SameMultiset t'.leaves t.leaves ∧
    t'.wpl ≤ t.wpl ∧
    t'.getAt p = some (.leaf wq) ∧
    (∀ r wr, t.getAt r = some (.leaf wr) → r ≠ p → r ≠ q → t'.getAt r = some (.leaf wr)) := by
  intro t'
  by_cases heq : p = q
  · subst heq
    have hw : wp = wq := by
      rw [hp] at hq
      injection hq with h1
      injection h1
    subst hw
    have ht' : t' = t := by simp [t', CodeTree.swapLeaves]
    rw [ht']
    refine ⟨rfl, sameMultiset_refl _, Nat.le_refl _, hp, fun r wr hr _ _ => hr⟩
  · have ht' : t' = (t.setAt p (.leaf wq)).setAt q (.leaf wp) := by
      simp [t', CodeTree.swapLeaves, heq]
    let t1 := t.setAt p (.leaf wq)
    have hq1 : t1.getAt q = some (.leaf wq) := CodeTree.getAt_setAt_ne t p q wp wq (.leaf wq) hp hq heq
    have hp1 : t1.getAt p = some (.leaf wq) := CodeTree.getAt_setAt_self t p (.leaf wp) (.leaf wq) hp
    have hheight : t'.height = t.height := by
      rw [ht']
      rw [CodeTree.setAt_leaf_height t1 q wq wp hq1]
      exact CodeTree.setAt_leaf_height t p wp wq hp
    have hms : SameMultiset t'.leaves t.leaves := by
      intro z
      rw [ht']
      have h1 := CodeTree.setAt_leaf_count t p wp wq z hp
      have h2 := CodeTree.setAt_leaf_count t1 q wq wp z hq1
      dsimp only [t1] at h2
      omega
    have hwpl : t'.wpl ≤ t.wpl := by
      rw [ht']
      have h1 := CodeTree.setAt_leaf_wpl t p wp wq hp
      have h2 := CodeTree.setAt_leaf_wpl t1 q wq wp hq1
      dsimp only [t1] at h2
      have hprod : wq * p.length + wp * q.length ≤ wp * p.length + wq * q.length := by
        have hdiff : (wp - wq) * (p.length - q.length) ≥ 0 := Nat.zero_le _
        have hsub1 : wp = wq + (wp - wq) := by omega
        have hsub2 : p.length = q.length + (p.length - q.length) := by omega
        rw [hsub1, hsub2]
        have ha : wq * (q.length + (p.length - q.length)) = wq * q.length + wq * (p.length - q.length) :=
          Nat.mul_add _ _ _
        have hb : (wq + (wp - wq)) * q.length = wq * q.length + (wp - wq) * q.length :=
          Nat.add_mul _ _ _
        have hc : (wq + (wp - wq)) * (q.length + (p.length - q.length)) =
            wq * q.length + wq * (p.length - q.length) + (wp - wq) * q.length +
            (wp - wq) * (p.length - q.length) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        omega
      omega
    have hgetp : t'.getAt p = some (.leaf wq) := by
      rw [ht']
      exact CodeTree.getAt_setAt_ne t1 q p wq wq (.leaf wp) hq1 hp1 (Ne.symm heq)
    have hgetr : ∀ r wr, t.getAt r = some (.leaf wr) → r ≠ p → r ≠ q → t'.getAt r = some (.leaf wr) := by
      intro r wr hr hrp hrq
      rw [ht']
      have hr1 : t1.getAt r = some (.leaf wr) :=
        CodeTree.getAt_setAt_ne t p r wp wr (.leaf wq) hp hr (Ne.symm hrp)
      exact CodeTree.getAt_setAt_ne t1 q r wq wr (.leaf wp) hq1 hr1 (Ne.symm hrq)
    exact ⟨hheight, hms, hwpl, hgetp, hgetr⟩

/-- Every full binary tree of height `≥ 1` has a deepest internal node whose two children
    are both leaves at depth `t.height`. -/
theorem CodeTree.exists_deepest_siblings (t : CodeTree) (hh : 1 ≤ t.height) :
    ∃ (p : Path) (a b : Nat),
      t.getAt p = some (.node (.leaf a) (.leaf b)) ∧ p.length + 1 = t.height := by
  induction t with
  | leaf _ => simp [CodeTree.height] at hh
  | node l r ihl ihr =>
    by_cases hmax : max l.height r.height = 0
    · have hl0 : l.height = 0 := by omega
      have hr0 : r.height = 0 := by omega
      cases l with
      | node _ _ => simp [CodeTree.height] at hl0
      | leaf a =>
        cases r with
        | node _ _ => simp [CodeTree.height] at hr0
        | leaf b =>
          refine ⟨[], a, b, rfl, ?_⟩
          simp [CodeTree.height]
    · by_cases hlr : r.height ≤ l.height
      · have hl1 : 1 ≤ l.height := by omega
        obtain ⟨p, a, b, hp, hlen⟩ := ihl hl1
        refine ⟨false :: p, a, b, ?_, ?_⟩
        · simpa [CodeTree.getAt] using hp
        · simp only [List.length_cons, CodeTree.height]
          omega
      · have hr1 : 1 ≤ r.height := by omega
        obtain ⟨p, a, b, hp, hlen⟩ := ihr hr1
        refine ⟨true :: p, a, b, ?_, ?_⟩
        · simpa [CodeTree.getAt] using hp
        · simp only [List.length_cons, CodeTree.height]
          omega

theorem CodeTree.getAt_append_left (t : CodeTree) (p : Path) (l r : CodeTree)
    (h : t.getAt p = some (.node l r)) : t.getAt (p ++ [false]) = some l := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons _ _ => simp [CodeTree.getAt] at h
  | node tl tr ihl ihr =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.node.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [CodeTree.getAt]
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        simp only [List.cons_append, CodeTree.getAt]
        exact ihl p' h
      | true =>
        simp only [CodeTree.getAt] at h
        simp only [List.cons_append, CodeTree.getAt]
        exact ihr p' h

theorem CodeTree.getAt_append_right (t : CodeTree) (p : Path) (l r : CodeTree)
    (h : t.getAt p = some (.node l r)) : t.getAt (p ++ [true]) = some r := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => simp [CodeTree.getAt] at h
    | cons _ _ => simp [CodeTree.getAt] at h
  | node tl tr ihl ihr =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.node.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [CodeTree.getAt]
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        simp only [List.cons_append, CodeTree.getAt]
        exact ihl p' h
      | true =>
        simp only [CodeTree.getAt] at h
        simp only [List.cons_append, CodeTree.getAt]
        exact ihr p' h

theorem CodeTree.getAt_node_of_children (t : CodeTree) (p : Path) (l r : CodeTree)
    (hl : t.getAt (p ++ [false]) = some l) (hr : t.getAt (p ++ [true]) = some r) :
    t.getAt p = some (.node l r) := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => simp [CodeTree.getAt] at hl
    | cons _ _ => simp [CodeTree.getAt] at hl
  | node tl tr ihl ihr =>
    cases p with
    | nil =>
      simp only [List.nil_append, CodeTree.getAt, Option.some.injEq] at hl hr
      subst hl; subst hr
      rfl
    | cons b p' =>
      cases b with
      | false =>
        simp only [List.cons_append, CodeTree.getAt] at hl hr
        exact ihl p' hl hr
      | true =>
        simp only [List.cons_append, CodeTree.getAt] at hl hr
        exact ihr p' hl hr

theorem CodeTree.exists_leaf_path (t : CodeTree) (w : Nat) (h : w ∈ t.leaves) :
    ∃ p : Path, t.getAt p = some (.leaf w) := by
  induction t with
  | leaf u =>
    simp only [CodeTree.leaves, List.mem_singleton] at h
    subst h
    exact ⟨[], rfl⟩
  | node l r ihl ihr =>
    simp only [CodeTree.leaves, List.mem_append] at h
    cases h with
    | inl hl =>
      obtain ⟨p, hp⟩ := ihl hl
      exact ⟨false :: p, hp⟩
    | inr hr =>
      obtain ⟨p, hp⟩ := ihr hr
      exact ⟨true :: p, hp⟩

theorem CodeTree.exists_other_leaf_path (t : CodeTree) (p : Path) (w0 w : Nat)
    (hp : t.getAt p = some (.leaf w0))
    (hcnt : (if w0 == w then 1 else 0) < t.leaves.count w) :
    ∃ q : Path, q ≠ p ∧ t.getAt q = some (.leaf w) := by
  induction t generalizing p with
  | leaf u =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.leaf.injEq] at hp
      subst hp
      simp [CodeTree.leaves, List.count_cons] at hcnt
    | cons _ _ => simp [CodeTree.getAt] at hp
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CodeTree.getAt] at hp
    | cons b p' =>
      simp only [CodeTree.leaves, List.count_append] at hcnt
      cases b with
      | false =>
        simp only [CodeTree.getAt] at hp
        by_cases hr : 0 < r.leaves.count w
        · have hmem : w ∈ r.leaves := List.count_pos_iff.mp hr
          obtain ⟨q, hq⟩ := CodeTree.exists_leaf_path r w hmem
          exact ⟨true :: q, by simp, hq⟩
        · have hl : (if w0 == w then 1 else 0) < l.leaves.count w := by omega
          obtain ⟨q, hne, hq⟩ := ihl p' hp hl
          exact ⟨false :: q, fun h => hne (by injection h), hq⟩
      | true =>
        simp only [CodeTree.getAt] at hp
        by_cases hl : 0 < l.leaves.count w
        · have hmem : w ∈ l.leaves := List.count_pos_iff.mp hl
          obtain ⟨q, hq⟩ := CodeTree.exists_leaf_path l w hmem
          exact ⟨false :: q, by simp, hq⟩
        · have hr : (if w0 == w then 1 else 0) < r.leaves.count w := by omega
          obtain ⟨q, hne, hq⟩ := ihr p' hp hr
          exact ⟨true :: q, fun h => hne (by injection h), hq⟩

/-! ### Collapsing a Sibling Pair `(leaf w1, leaf w2)` into `leaf (w1 + w2)` -/

theorem CodeTree.collapse_weight (t : CodeTree) (p : Path) (w1 w2 : Nat)
    (h : t.getAt p = some (.node (.leaf w1) (.leaf w2))) :
    (t.setAt p (.leaf (w1 + w2))).weight = t.weight := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.node.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [CodeTree.setAt, CodeTree.weight]
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.weight, ihl p' h]
      | true =>
        simp only [CodeTree.getAt] at h
        simp only [CodeTree.setAt, CodeTree.weight, ihr p' h]

theorem CodeTree.collapse_wpl (t : CodeTree) (p : Path) (w1 w2 : Nat)
    (h : t.getAt p = some (.node (.leaf w1) (.leaf w2))) :
    t.wpl = (t.setAt p (.leaf (w1 + w2))).wpl + w1 + w2 := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.node.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [CodeTree.setAt, CodeTree.wpl, CodeTree.weight]
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have hwpl := ihl p' h
        have hwt := CodeTree.collapse_weight l p' w1 w2 h
        simp only [CodeTree.setAt, CodeTree.wpl, hwt]
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have hwpl := ihr p' h
        have hwt := CodeTree.collapse_weight r p' w1 w2 h
        simp only [CodeTree.setAt, CodeTree.wpl, hwt]
        omega

theorem CodeTree.collapse_count (t : CodeTree) (p : Path) (w1 w2 z : Nat)
    (h : t.getAt p = some (.node (.leaf w1) (.leaf w2))) :
    (t.setAt p (.leaf (w1 + w2))).leaves.count z +
      (if w1 == z then 1 else 0) + (if w2 == z then 1 else 0) =
    t.leaves.count z + (if (w1 + w2) == z then 1 else 0) := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp [CodeTree.getAt] at h
  | node l r ihl ihr =>
    cases p with
    | nil =>
      simp only [CodeTree.getAt, Option.some.injEq, CodeTree.node.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [CodeTree.setAt, CodeTree.leaves, List.count_cons]
      omega
    | cons b p' =>
      cases b with
      | false =>
        simp only [CodeTree.getAt] at h
        have := ihl p' h
        simp only [CodeTree.setAt, CodeTree.leaves, List.count_append]
        omega
      | true =>
        simp only [CodeTree.getAt] at h
        have := ihr p' h
        simp only [CodeTree.setAt, CodeTree.leaves, List.count_append]
        omega

/-- **Sibling / Exchange Lemma (Huffman 1952)**:
    Given any full binary tree `t` whose leaf multiset is `w1 :: w2 :: rest` with
    `w1 ≤ w2` and `∀ w ∈ rest, w2 ≤ w`, there exists a tree `t'` with the same leaf multiset
    having `w1` and `w2` as deepest siblings (`t'.wpl ≤ t.wpl`), AND collapsing them yields a
    tree `t_merged` with leaf multiset `(w1 + w2) :: rest` and `t_merged.wpl + w1 + w2 ≤ t.wpl`. -/
theorem sibling_exchange_lemma (t : CodeTree) (w1 w2 : Nat) (rest : List Nat)
    (hms : SameMultiset t.leaves (w1 :: w2 :: rest))
    (h12 : w1 ≤ w2) (hmin : ∀ w ∈ rest, w2 ≤ w) :
    ∃ t_merged : CodeTree,
      SameMultiset t_merged.leaves ((w1 + w2) :: rest) ∧
      t_merged.wpl + w1 + w2 ≤ t.wpl := by
  -- First, `t` must have height ≥ 1 since it has at least 2 leaves.
  have hh : 1 ≤ t.height := by
    cases t with
    | leaf u =>
      exfalso
      have c1 := hms w1
      have c2 := hms w2
      simp only [CodeTree.leaves, List.count_cons, List.count_nil] at c1 c2
      by_cases h : w1 = w2
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte] at c1
        split at c1 <;> omega
      · have h12' : (w2 == w1) = false := beq_false_of_ne (Ne.symm h)
        have h21' : (w1 == w2) = false := beq_false_of_ne h
        simp only [beq_self_eq_true, h12', Bool.false_eq_true, ↓reduceIte] at c1
        simp only [beq_self_eq_true, h21', Bool.false_eq_true, ↓reduceIte] at c2
        by_cases hu1 : u = w1
        · subst hu1
          simp only [h21', Bool.false_eq_true, ↓reduceIte] at c2
          omega
        · have hu1' : (u == w1) = false := beq_false_of_ne hu1
          simp only [hu1', Bool.false_eq_true, ↓reduceIte] at c1
          omega
    | node _ _ => simp [CodeTree.height]
  -- Find a deepest sibling pair at path `p`.
  obtain ⟨p, a, b, hp_node, hp_len⟩ := CodeTree.exists_deepest_siblings t hh
  let pL := p ++ [false]
  let pR := p ++ [true]
  have hpL : t.getAt pL = some (.leaf a) := CodeTree.getAt_append_left t p (.leaf a) (.leaf b) hp_node
  have hpR : t.getAt pR = some (.leaf b) := CodeTree.getAt_append_right t p (.leaf a) (.leaf b) hp_node
  have hpLR_ne : pL ≠ pR := by
    intro h
    have := List.append_cancel_left h
    simp at this
  have hlen_pL : pL.length = t.height := by simp [pL, hp_len]
  have hlen_pR : pR.length = t.height := by simp [pR, hp_len]
  -- Every leaf weight in `t` is ≥ w1.
  have hge_w1 : ∀ u, u ∈ t.leaves → w1 ≤ u := by
    intro u hu
    have hpos : 0 < (w1 :: w2 :: rest).count u := by
      rw [← hms u]; exact List.count_pos_iff.mpr hu
    have hmem : u ∈ w1 :: w2 :: rest := List.count_pos_iff.mp hpos
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Nat.le_refl _
    · rcases List.mem_cons.mp hmem' with rfl | hmem''
      · exact h12
      · exact Nat.le_trans h12 (hmin u hmem'')
  -- Helper: any path to a leaf is in `t.leaves`.
  have mem_of_getAt : ∀ (tr : CodeTree) (q : Path) (u : Nat),
      tr.getAt q = some (.leaf u) → u ∈ tr.leaves := by
    intro tr
    induction tr with
    | leaf v =>
      intro q u hq
      cases q with
      | nil =>
        simp only [CodeTree.getAt, Option.some.injEq, CodeTree.leaf.injEq] at hq
        subst hq; simp [CodeTree.leaves]
      | cons _ _ => simp [CodeTree.getAt] at hq
    | node l r ihl ihr =>
      intro q u hq
      cases q with
      | nil => simp [CodeTree.getAt] at hq
      | cons dir q' =>
        cases dir with
        | false =>
          simp only [CodeTree.getAt] at hq
          exact List.mem_append_left _ (ihl q' u hq)
        | true =>
          simp only [CodeTree.getAt] at hq
          exact List.mem_append_right _ (ihr q' u hq)
  -- Step 1: Find a leaf `w1` at some path `q1` and swap it into `pL`.
  have hw1_mem : w1 ∈ t.leaves := by
    rw [← List.count_pos_iff, hms w1, List.count_cons]
    simp
  obtain ⟨q1, hq1⟩ := CodeTree.exists_leaf_path t w1 hw1_mem
  have ha_ge : w1 ≤ a := hge_w1 a (mem_of_getAt t pL a hpL)
  have hq1_len : q1.length ≤ pL.length := by
    rw [hlen_pL]; exact CodeTree.getAt_leaf_depth_le t q1 w1 hq1
  let t1 := t.swapLeaves pL q1 a w1
  obtain ⟨ht1_h, ht1_ms, ht1_wpl, ht1_pL, ht1_other⟩ :=
    CodeTree.swapLeaves_props t pL q1 a w1 hpL hq1 ha_ge hq1_len
  -- In `t1`, `pR` still holds some leaf `b1`.
  have hb1_exists : ∃ b1, t1.getAt pR = some (.leaf b1) := by
    by_cases hq1R : q1 = pR
    · subst hq1R
      have hne : pL ≠ pR := hpLR_ne
      have ht1_eq : t1 = (t.setAt pL (.leaf w1)).setAt pR (.leaf a) := by
        simp [t1, CodeTree.swapLeaves, hne]
      refine ⟨a, ?_⟩
      rw [ht1_eq]
      have h1 : (t.setAt pL (.leaf w1)).getAt pR = some (.leaf w1) :=
        CodeTree.getAt_setAt_ne t pL pR a w1 (.leaf w1) hpL hq1 hne
      exact CodeTree.getAt_setAt_self (t.setAt pL (.leaf w1)) pR (.leaf w1) (.leaf a) h1
    · exact ⟨b, ht1_other pR b hpR (Ne.symm hpLR_ne) (Ne.symm hq1R)⟩
  obtain ⟨b1, ht1_pR⟩ := hb1_exists
  -- Step 2: In `t1`, find a leaf `w2` at some path `q2 ≠ pL` and swap it into `pR`.
  have ht1_ms_ws : SameMultiset t1.leaves (w1 :: w2 :: rest) := sameMultiset_trans ht1_ms hms
  have hcnt_w2 : (if w1 == w2 then 1 else 0) < t1.leaves.count w2 := by
    rw [ht1_ms_ws w2, List.count_cons, List.count_cons]
    simp
  obtain ⟨q2, hq2_ne_pL, hq2⟩ := CodeTree.exists_other_leaf_path t1 pL w1 w2 ht1_pL hcnt_w2
  -- Show `w2 ≤ b1`: since `pR ≠ pL` and `t1` has `w1` at `pL` and `b1` at `pR`,
  -- `b1` has count strictly greater than `(if w1 == b1 then 1 else 0)` in `w1 :: w2 :: rest`.
  have hb1_ge : w2 ≤ b1 := by
    -- If `b1 < w2`, then `b1` cannot be in `w2 :: rest`, so its count in `t1.leaves` is at most
    -- `(if w1 == b1 then 1 else 0)`. Yet `t1` has two distinct leaves: `w1` at `pL` and `b1` at `pR`!
    by_cases hlt : b1 < w2
    · -- Prove `t1` has count ≥ `(if w1 == b1 then 1 else 0) + 1` for `b1`!
      have hcnt_b1 : (if w1 == b1 then 1 else 0) < t1.leaves.count b1 := by
        -- Use a general helper: two distinct leaf paths contribute to count.
        have htwo : ∀ (tr : CodeTree) (pa pb : Path) (wa wb : Nat),
            pa ≠ pb → tr.getAt pa = some (.leaf wa) → tr.getAt pb = some (.leaf wb) →
            (if wa == wb then 1 else 0) < tr.leaves.count wb := by
          intro tr
          induction tr with
          | leaf v =>
            intro pa pb wa wb hne hpa hpb
            cases pa <;> cases pb
            · exact absurd rfl hne
            · simp [CodeTree.getAt] at hpb
            · simp [CodeTree.getAt] at hpa
            · simp [CodeTree.getAt] at hpa
          | node l r ihl ihr =>
            intro pa pb wa wb hne hpa hpb
            cases pa with
            | nil => simp [CodeTree.getAt] at hpa
            | cons ba pa' =>
              cases pb with
              | nil => simp [CodeTree.getAt] at hpb
              | cons bb pb' =>
                simp only [CodeTree.leaves, List.count_append]
                cases ba <;> cases bb
                · simp only [CodeTree.getAt] at hpa hpb
                  have := ihl pa' pb' wa wb (fun h => hne (by rw [h])) hpa hpb
                  omega
                · simp only [CodeTree.getAt] at hpa hpb
                  have hml : wa ∈ l.leaves := mem_of_getAt l pa' wa hpa
                  have hmr : wb ∈ r.leaves := mem_of_getAt r pb' wb hpb
                  have hpl : 0 < l.leaves.count wa := List.count_pos_iff.mpr hml
                  have hpr : 0 < r.leaves.count wb := List.count_pos_iff.mpr hmr
                  by_cases he : wa == wb
                  · have : wa = wb := eq_of_beq he
                    subst this
                    simp; omega
                  · simp [he]; omega
                · simp only [CodeTree.getAt] at hpa hpb
                  have hmr : wa ∈ r.leaves := mem_of_getAt r pa' wa hpa
                  have hml : wb ∈ l.leaves := mem_of_getAt l pb' wb hpb
                  have hpr : 0 < r.leaves.count wa := List.count_pos_iff.mpr hmr
                  have hpl : 0 < l.leaves.count wb := List.count_pos_iff.mpr hml
                  by_cases he : wa == wb
                  · have : wa = wb := eq_of_beq he
                    subst this
                    simp; omega
                  · simp [he]; omega
                · simp only [CodeTree.getAt] at hpa hpb
                  have := ihr pa' pb' wa wb (fun h => hne (by rw [h])) hpa hpb
                  omega
        exact htwo t1 pL pR w1 b1 hpLR_ne ht1_pL ht1_pR
      rw [ht1_ms_ws b1, List.count_cons, List.count_cons] at hcnt_b1
      have hne2 : (w2 == b1) = false := beq_false_of_ne (by omega)
      have hnot_rest : rest.count b1 = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have := hmin b1 hmem
        omega
      simp only [hne2, Bool.false_eq_true, ↓reduceIte, hnot_rest] at hcnt_b1
      omega
    · omega
  have hq2_len : q2.length ≤ pR.length := by
    rw [hlen_pR, ← ht1_h]
    exact CodeTree.getAt_leaf_depth_le t1 q2 w2 hq2
  let t2 := t1.swapLeaves pR q2 b1 w2
  obtain ⟨_, ht2_ms, ht2_wpl, ht2_pR, ht2_other⟩ :=
    CodeTree.swapLeaves_props t1 pR q2 b1 w2 ht1_pR hq2 hb1_ge hq2_len
  have ht2_pL : t2.getAt pL = some (.leaf w1) :=
    ht2_other pL w1 ht1_pL hpLR_ne (Ne.symm hq2_ne_pL)
  -- Now `t2` has `node (leaf w1) (leaf w2)` at path `p`!
  have ht2_node : t2.getAt p = some (.node (.leaf w1) (.leaf w2)) :=
    CodeTree.getAt_node_of_children t2 p (.leaf w1) (.leaf w2) ht2_pL ht2_pR
  -- Step 3: Collapse `node (leaf w1) (leaf w2)` into `leaf (w1 + w2)`.
  let t_merged := t2.setAt p (.leaf (w1 + w2))
  refine ⟨t_merged, ?_, ?_⟩
  · intro z
    have hc := CodeTree.collapse_count t2 p w1 w2 z ht2_node
    have hms2 : t2.leaves.count z = (w1 :: w2 :: rest).count z :=
      sameMultiset_trans ht2_ms ht1_ms_ws z
    simp only [List.count_cons] at hms2 ⊢
    dsimp only [t_merged]
    omega
  · have hcol := CodeTree.collapse_wpl t2 p w1 w2 ht2_node
    dsimp only [t_merged]
    have h1 : t2.wpl ≤ t1.wpl := ht2_wpl
    have h2 : t1.wpl ≤ t.wpl := ht1_wpl
    omega

/-! ### Part 4: Huffman's Greedy Algorithm and Optimality Proof (Huffman 1952) -/

/-- Insert a `CodeTree` into a forest sorted by non-decreasing total weight. -/
def insertTree (t : CodeTree) : List CodeTree → List CodeTree
  | [] => [t]
  | u :: us => if t.weight ≤ u.weight then t :: u :: us else u :: insertTree t us

/-- Sort a forest of `CodeTree`s by non-decreasing total weight. -/
def sortForest : List CodeTree → List CodeTree
  | [] => []
  | t :: ts => insertTree t (sortForest ts)

theorem length_insertTree (t : CodeTree) (ts : List CodeTree) :
    (insertTree t ts).length = ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [insertTree]
    split <;> simp [ih]

theorem length_sortForest (ts : List CodeTree) : (sortForest ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sortForest, length_insertTree, ih]

/-- Repeatedly merge the two lightest trees in a sorted forest until one tree remains. -/
def huffmanLoop : List CodeTree → CodeTree
  | [] => .leaf 0
  | [t] => t
  | t1 :: t2 :: rest =>
    huffmanLoop (insertTree (.node t1 t2) rest)
termination_by ts => ts.length
decreasing_by
  simp only [length_insertTree, List.length_cons]
  omega

/-- **Huffman's Greedy Algorithm (1952)**:
    Given a list of symbol frequencies `ws`, build the optimal prefix-free binary code tree. -/
def huffman (ws : List Nat) : CodeTree :=
  huffmanLoop (sortForest (ws.map CodeTree.leaf))

/-- Sum of `wpl` over a forest of trees. -/
def forestWpl : List CodeTree → Nat
  | [] => 0
  | t :: ts => t.wpl + forestWpl ts

/-- Replace each tree in a forest by a single leaf carrying its total weight. -/
def flattenForest (ts : List CodeTree) : List CodeTree :=
  ts.map (fun t => CodeTree.leaf t.weight)

theorem insertTree_flatten (t : CodeTree) (ts : List CodeTree) :
    flattenForest (insertTree t ts) = insertTree (.leaf t.weight) (flattenForest ts) := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [insertTree, flattenForest, List.map_cons, CodeTree.weight]
    by_cases h : t.weight ≤ u.weight
    · simp [h]
    · simp only [h, ↓reduceIte, List.map_cons]
      congr 1

theorem forestWpl_insertTree (t : CodeTree) (ts : List CodeTree) :
    forestWpl (insertTree t ts) = t.wpl + forestWpl ts := by
  induction ts with
  | nil => simp [insertTree, forestWpl]
  | cons u us ih =>
    simp only [insertTree]
    split
    · simp [forestWpl]
    · simp [forestWpl, ih]
      omega

theorem forestWpl_flattenForest (ts : List CodeTree) :
    forestWpl (flattenForest ts) = 0 := by
  induction ts with
  | nil => rfl
  | cons x xs ihx =>
    simp only [flattenForest, List.map_cons, forestWpl, CodeTree.wpl, Nat.zero_add]
    exact ihx

theorem flattenForest_map_leaf (ws : List Nat) :
    flattenForest (ws.map CodeTree.leaf) = ws.map CodeTree.leaf := by
  induction ws with
  | nil => rfl
  | cons x xs _ => simp [flattenForest, CodeTree.weight]

theorem forestWpl_map_leaf (ws : List Nat) :
    forestWpl (ws.map CodeTree.leaf) = 0 := by
  induction ws with
  | nil => rfl
  | cons x xs ihx => simp [forestWpl, CodeTree.wpl, ihx]

/-- **Forest WPL Decomposition Lemma**:
    Because `huffmanLoop` makes merge decisions based solely on tree weights,
    `(huffmanLoop ts).wpl = (huffmanLoop (flattenForest ts)).wpl + forestWpl ts`. -/
theorem huffmanLoop_wpl_flatten (n : Nat) :
    ∀ ts : List CodeTree, ts.length ≤ n →
      (huffmanLoop ts).wpl = (huffmanLoop (flattenForest ts)).wpl + forestWpl ts := by
  induction n with
  | zero =>
    intro ts hlen
    cases ts with
    | nil => simp [huffmanLoop, flattenForest, forestWpl, CodeTree.wpl]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro ts hlen
    match ts with
    | [] => simp [huffmanLoop, flattenForest, forestWpl, CodeTree.wpl]
    | [t] => simp [huffmanLoop, flattenForest, forestWpl, CodeTree.wpl]
    | t1 :: t2 :: rest =>
      have hlen' : (insertTree (.node t1 t2) rest).length ≤ m := by
        rw [length_insertTree]
        simp only [List.length_cons] at hlen
        omega
      have h1 : huffmanLoop (t1 :: t2 :: rest) = huffmanLoop (insertTree (.node t1 t2) rest) := by
        conv => lhs; unfold huffmanLoop
      have h2 : huffmanLoop (flattenForest (t1 :: t2 :: rest)) =
          huffmanLoop (insertTree (.node (.leaf t1.weight) (.leaf t2.weight)) (flattenForest rest)) := by
        simp only [flattenForest, List.map_cons]
        conv => lhs; unfold huffmanLoop
      rw [h1, h2]
      have ih1 := ih (insertTree (.node t1 t2) rest) hlen'
      have hlen2 : (insertTree (.node (.leaf t1.weight) (.leaf t2.weight)) (flattenForest rest)).length ≤ m := by
        rw [length_insertTree]
        simp only [flattenForest, List.length_map]
        simp only [List.length_cons] at hlen
        omega
      have ih2 := ih (insertTree (.node (.leaf t1.weight) (.leaf t2.weight)) (flattenForest rest)) hlen2
      rw [ih1, ih2]
      have hflat : flattenForest (insertTree (.node t1 t2) rest) =
          flattenForest (insertTree (.node (.leaf t1.weight) (.leaf t2.weight)) (flattenForest rest)) := by
        rw [insertTree_flatten, insertTree_flatten]
        simp only [CodeTree.weight, flattenForest, List.map_map]
        have hcomp : ((fun t : CodeTree => CodeTree.leaf t.weight) ∘ (fun t : CodeTree => CodeTree.leaf t.weight)) =
            (fun t : CodeTree => CodeTree.leaf t.weight) := rfl
        rw [hcomp]
      rw [hflat]
      rw [forestWpl_insertTree, forestWpl_insertTree, forestWpl_flattenForest]
      simp only [CodeTree.wpl, CodeTree.weight, forestWpl]
      omega

/-- Forest of leaves sorted by weight. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem sortForest_map_leaf (ws : List Nat) :
    sortForest (ws.map CodeTree.leaf) = (sortNat ws).map CodeTree.leaf := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, sortForest, sortNat, ih]
    generalize sortNat ws = ys
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, insertTree, insertNat, CodeTree.weight]
      by_cases h : w ≤ y <;> simp [h, ihy]

theorem insertNat_mem (x y : Nat) (xs : List Nat) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons a as ih =>
    simp only [insertNat]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem count_insertNat (x y : Nat) (xs : List Nat) :
    (insertNat x xs).count y = (if x == y then 1 else 0) + xs.count y := by
  induction xs with
  | nil => simp [insertNat, List.count_cons, Nat.add_comm]
  | cons a as ih =>
    simp only [insertNat]
    split
    · simp [List.count_cons]; omega
    · simp [List.count_cons, ih]; omega

theorem sameMultiset_sortNat (ws : List Nat) : SameMultiset (sortNat ws) ws := by
  induction ws with
  | nil => exact sameMultiset_refl []
  | cons w ws ih =>
    intro z
    simp [sortNat, count_insertNat, List.count_cons, ih z]
    omega

theorem length_insertNat (x : Nat) (xs : List Nat) : (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [insertNat]
    split <;> simp [ih]

theorem length_sortNat (ws : List Nat) : (sortNat ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [sortNat, length_insertNat, ih]

inductive SortedNat : List Nat → Prop where
  | nil : SortedNat []
  | single (a : Nat) : SortedNat [a]
  | cons {a b : Nat} {xs : List Nat} : a ≤ b → SortedNat (b :: xs) → SortedNat (a :: b :: xs)

theorem sortedNat_tail {a : Nat} {xs : List Nat} (h : SortedNat (a :: xs)) : SortedNat xs := by
  cases h with
  | single _ => exact SortedNat.nil
  | cons _ hs => exact hs

theorem sortedNat_head_le {a : Nat} {xs : List Nat} (h : SortedNat (a :: xs)) :
    ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy => exact Nat.le_trans hab (ih hby x hxy)

theorem insertNat_sorted (x : Nat) {xs : List Nat} (hs : SortedNat xs) :
    SortedNat (insertNat x xs) := by
  induction xs with
  | nil => exact SortedNat.single x
  | cons a as ih =>
    simp only [insertNat]
    split
    · exact SortedNat.cons ‹x ≤ a› hs
    · have hlt : a ≤ x := Nat.le_of_lt (Nat.gt_of_not_le ‹¬ x ≤ a›)
      have htail := ih (sortedNat_tail hs)
      cases hres : insertNat x as with
      | nil =>
        have := length_insertNat x as
        rw [hres] at this; simp at this
      | cons b bs =>
        have hb : b ∈ insertNat x as := by rw [hres]; exact List.Mem.head bs
        rw [insertNat_mem] at hb
        have hab : a ≤ b := by
          cases hb with
          | inl hbx => rw [hbx]; exact hlt
          | inr hbas => exact sortedNat_head_le hs b hbas
        rw [hres] at htail
        exact SortedNat.cons hab htail

theorem sortNat_sorted (ws : List Nat) : SortedNat (sortNat ws) := by
  induction ws with
  | nil => exact SortedNat.nil
  | cons w ws ih => exact insertNat_sorted w ih

theorem sortNat_idempotent (ws : List Nat) (hs : SortedNat ws) : sortNat ws = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [sortNat, ih (sortedNat_tail hs)]
    cases ws with
    | nil => rfl
    | cons u us =>
      cases hs with
      | cons hwu _ =>
        simp [insertNat, hwu]

theorem insertTree_map_leaf (w : Nat) (ys : List Nat) :
    insertTree (.leaf w) (ys.map CodeTree.leaf) = (insertNat w ys).map CodeTree.leaf := by
  induction ys with
  | nil => rfl
  | cons y ys ihy =>
    simp only [List.map_cons, insertTree, insertNat, CodeTree.weight]
    by_cases h : w ≤ y <;> simp [h, ihy]

/-- **Huffman Merge WPL Identity**:
    If `sortNat ws = w1 :: w2 :: rest`, then
    `(huffman ws).wpl = (huffman ((w1 + w2) :: rest)).wpl + w1 + w2`. -/
theorem huffman_merge_wpl (ws : List Nat) (w1 w2 : Nat) (rest : List Nat)
    (hsort : sortNat ws = w1 :: w2 :: rest) :
    (huffman ws).wpl = (huffman ((w1 + w2) :: rest)).wpl + w1 + w2 := by
  have hsr : SortedNat rest := sortedNat_tail (sortedNat_tail (hsort ▸ sortNat_sorted ws))
  unfold huffman
  rw [sortForest_map_leaf, hsort]
  simp only [List.map_cons]
  have hstep : huffmanLoop (CodeTree.leaf w1 :: CodeTree.leaf w2 :: rest.map CodeTree.leaf) =
      huffmanLoop (insertTree (.node (.leaf w1) (.leaf w2)) (rest.map CodeTree.leaf)) := by
    conv => lhs; unfold huffmanLoop
  rw [hstep]
  rw [huffmanLoop_wpl_flatten _ _ (Nat.le_refl _)]
  rw [insertTree_flatten, flattenForest_map_leaf, forestWpl_insertTree, forestWpl_map_leaf]
  simp only [CodeTree.wpl, CodeTree.weight]
  rw [← List.map_cons, sortForest_map_leaf]
  simp only [sortNat, sortNat_idempotent rest hsr]
  rw [insertTree_map_leaf]
  omega

/-- Preservation of leaf multiset by `huffmanLoop`. -/
def forestLeaves : List CodeTree → List Nat
  | [] => []
  | t :: ts => t.leaves ++ forestLeaves ts

theorem forestLeaves_insertTree (t : CodeTree) (ts : List CodeTree) :
    SameMultiset (forestLeaves (insertTree t ts)) (t.leaves ++ forestLeaves ts) := by
  induction ts with
  | nil => exact sameMultiset_refl _
  | cons u us ih =>
    simp only [insertTree]
    split
    · exact sameMultiset_refl _
    · intro z
      simp only [forestLeaves, List.count_append]
      have := ih z
      simp only [List.count_append] at this
      omega

theorem huffmanLoop_leaves (n : Nat) :
    ∀ ts : List CodeTree, ts ≠ [] → ts.length ≤ n →
      SameMultiset (huffmanLoop ts).leaves (forestLeaves ts) := by
  induction n with
  | zero =>
    intro ts hne hlen
    cases ts with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro ts hne hlen
    match ts with
    | [] => exact absurd rfl hne
    | [t] =>
      intro z
      simp [huffmanLoop, forestLeaves]
    | t1 :: t2 :: rest =>
      have hstep : huffmanLoop (t1 :: t2 :: rest) = huffmanLoop (insertTree (.node t1 t2) rest) := by
        conv => lhs; unfold huffmanLoop
      rw [hstep]
      have hne' : insertTree (.node t1 t2) rest ≠ [] := by
        intro h
        have := length_insertTree (.node t1 t2) rest
        rw [h] at this; simp at this
      have hlen' : (insertTree (.node t1 t2) rest).length ≤ m := by
        rw [length_insertTree]
        simp only [List.length_cons] at hlen
        omega
      have ih' := ih (insertTree (.node t1 t2) rest) hne' hlen'
      intro z
      rw [ih' z, forestLeaves_insertTree (.node t1 t2) rest z]
      simp [forestLeaves, CodeTree.leaves, List.count_append]

theorem huffman_leaves (ws : List Nat) (hne : ws ≠ []) :
    SameMultiset (huffman ws).leaves ws := by
  unfold huffman
  rw [sortForest_map_leaf]
  have hne' : (sortNat ws).map CodeTree.leaf ≠ [] := by
    intro h
    have hlen : ((sortNat ws).map CodeTree.leaf).length = ws.length := by
      rw [List.length_map, length_sortNat]
    rw [h] at hlen
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  have h1 := huffmanLoop_leaves _ _ hne' (Nat.le_refl _)
  have h2 : forestLeaves ((sortNat ws).map CodeTree.leaf) = sortNat ws := by
    generalize sortNat ws = ys
    induction ys with
    | nil => rfl
    | cons y ys ihy => simp [forestLeaves, CodeTree.leaves, ihy]
  rw [h2] at h1
  exact sameMultiset_trans h1 (sameMultiset_sortNat ws)

/-- **Huffman Coding Optimality Theorem (Huffman 1952)**:
    For every nonempty list of symbol frequencies `ws`, `huffman ws`:
    1. has the exact same leaf multiset as `ws`,
    2. satisfies Kraft's equality `∑ 2^(D - depth) = 2^D`, and
    3. minimizes weighted external path length `WPL` over all full binary code trees
       with leaf multiset `ws`. -/
theorem huffman_optimal_aux (n : Nat) :
    ∀ (ws : List Nat), ws.length = n + 1 →
      ∀ t : CodeTree, SameMultiset t.leaves ws → (huffman ws).wpl ≤ t.wpl := by
  induction n with
  | zero =>
    intro ws hlen t _
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      cases rest with
      | nil =>
        simp [huffman, sortForest, insertTree, huffmanLoop, CodeTree.wpl]
      | cons _ _ => simp at hlen
  | succ m ih =>
    intro ws hlen t hms
    have hlen_sort : (sortNat ws).length = m + 2 := by rw [length_sortNat, hlen]
    cases hsort : sortNat ws with
    | nil => rw [hsort] at hlen_sort; simp at hlen_sort
    | cons w1 rest1 =>
      cases rest1 with
      | nil => rw [hsort] at hlen_sort; simp at hlen_sort
      | cons w2 rest =>
        have hlen_rest : ((w1 + w2) :: rest).length = m + 1 := by
          rw [hsort] at hlen_sort
          simp only [List.length_cons] at hlen_sort ⊢
          omega
        have hs : SortedNat (w1 :: w2 :: rest) := hsort ▸ sortNat_sorted ws
        have h12 : w1 ≤ w2 := by
          cases hs with
          | cons h _ => exact h
        have hmin : ∀ w ∈ rest, w2 ≤ w := sortedNat_head_le (sortedNat_tail hs)
        have hms_sorted : SameMultiset t.leaves (w1 :: w2 :: rest) := by
          rw [← hsort]
          exact sameMultiset_trans hms (sameMultiset_symm (sameMultiset_sortNat ws))
        obtain ⟨t_merged, hms_m, hwpl_m⟩ := sibling_exchange_lemma t w1 w2 rest hms_sorted h12 hmin
        have hih := ih ((w1 + w2) :: rest) hlen_rest t_merged hms_m
        have hmerge := huffman_merge_wpl ws w1 w2 rest hsort
        omega

theorem huffman_optimal (ws : List Nat) (hne : ws ≠ []) :
    SameMultiset (huffman ws).leaves ws ∧
    (huffman ws).kraftSum (huffman ws).height = 2 ^ (huffman ws).height ∧
    (∀ t : CodeTree, SameMultiset t.leaves ws → (huffman ws).wpl ≤ t.wpl) := by
  refine ⟨huffman_leaves ws hne, kraft_equality_full_tree (huffman ws) _ (Nat.le_refl _), ?_⟩
  cases hlen : ws.length with
  | zero =>
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ m =>
    exact huffman_optimal_aux m ws hlen

end Algorithms.HuffmanCoding

#print axioms Algorithms.HuffmanCoding.kraft_inequality
#print axioms Algorithms.HuffmanCoding.kraft_equality_full_tree
#print axioms Algorithms.HuffmanCoding.sibling_exchange_lemma
#print axioms Algorithms.HuffmanCoding.huffman_merge_wpl
#print axioms Algorithms.HuffmanCoding.huffman_optimal
