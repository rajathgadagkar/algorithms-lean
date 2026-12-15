/-
  Theorem 63: Trie (Prefix Tree) — Exact Dictionary Semantics & Prefix Characterization
  (de la Briandais 1959, Fredkin 1960)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.TriePrefixTree

inductive Trie (α : Type) where
  | node (isEnd : Bool) (children : List (α × Trie α))

section Operations

variable {α : Type} [DecidableEq α]

def empty : Trie α :=
  .node false []

def isEmpty : Trie α → Bool
  | .node false [] => true
  | _ => false

def lookupChild (c : α) : List (α × Trie α) → Option (Trie α)
  | [] => none
  | (k, t) :: rest => if k = c then some t else lookupChild c rest

def setChild (c : α) (t : Trie α) : List (α × Trie α) → List (α × Trie α)
  | [] => [(c, t)]
  | (k, t') :: rest => if k = c then (k, t) :: rest else (k, t') :: setChild c t rest

def removeChild (c : α) : List (α × Trie α) → List (α × Trie α)
  | [] => []
  | (k, t') :: rest => if k = c then removeChild c rest else (k, t') :: removeChild c rest

def member : Trie α → List α → Bool
  | .node isEnd _, [] => isEnd
  | .node _ cs, c :: rest =>
      match lookupChild c cs with
      | none => false
      | some child => member child rest

def insert : List α → Trie α → Trie α
  | [], .node _ cs => .node true cs
  | c :: rest, .node isEnd cs =>
      let child := (lookupChild c cs).getD empty
      .node isEnd (setChild c (insert rest child) cs)

def delete : List α → Trie α → Trie α
  | [], .node _ cs => .node false cs
  | c :: rest, .node isEnd cs =>
      match lookupChild c cs with
      | none => .node isEnd cs
      | some child =>
          let child' := delete rest child
          if isEmpty child' then
            .node isEnd (removeChild c cs)
          else
            .node isEnd (setChild c child' cs)

def hasPrefix : List α → Trie α → Bool
  | [], t => !isEmpty t
  | c :: rest, .node _ cs =>
      match lookupChild c cs with
      | none => false
      | some child => hasPrefix rest child

/-- A trie is well-formed / pruned if every child in every node's child list
    is non-empty and recursively pruned. -/
inductive Pruned : Trie α → Prop where
  | node (isEnd : Bool) (cs : List (α × Trie α))
      (hne : ∀ p ∈ cs, isEmpty p.2 = false)
      (hsub : ∀ p ∈ cs, Pruned p.2) :
      Pruned (.node isEnd cs)

/-! ### Child-Map Lemmas -/

theorem lookupChild_mem {c : α} {t : Trie α} {cs : List (α × Trie α)}
    (h : lookupChild c cs = some t) : (c, t) ∈ cs := by
  induction cs with
  | nil => simp [lookupChild] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, t'⟩
    simp only [lookupChild] at h
    split at h
    · rename_i heq
      subst heq
      injection h with ht
      subst ht
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookupChild_setChild (a c : α) (t : Trie α) (cs : List (α × Trie α)) :
    lookupChild a (setChild c t cs) = if a = c then some t else lookupChild a cs := by
  induction cs with
  | nil =>
    simp only [setChild, lookupChild]
    by_cases h : a = c
    · subst h; simp
    · have h' : c ≠ a := fun e => h e.symm
      simp [h, h']
  | cons hd tl ih =>
    rcases hd with ⟨k, t'⟩
    simp only [setChild]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, lookupChild]
      by_cases hka : k = a
      · subst hka; simp
      · have hak : a ≠ k := fun e => hka e.symm
        simp [hka, hak]
    · simp only [hkc, ↓reduceIte, lookupChild]
      by_cases hka : k = a
      · subst hka
        have hkc' : k ≠ c := hkc
        simp [hkc']
      · simp only [hka, ↓reduceIte]
        exact ih

theorem lookupChild_removeChild (a c : α) (cs : List (α × Trie α)) :
    lookupChild a (removeChild c cs) = if a = c then none else lookupChild a cs := by
  induction cs with
  | nil =>
    simp [removeChild, lookupChild]
  | cons hd tl ih =>
    rcases hd with ⟨k, t'⟩
    simp only [removeChild]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, ih, lookupChild]
      by_cases hak : a = k
      · subst hak; simp
      · have hka : k ≠ a := fun e => hak e.symm
        simp [hak, hka]
    · simp only [hkc, ↓reduceIte, lookupChild]
      by_cases hka : k = a
      · subst hka
        simp [hkc]
      · simp only [hka, ↓reduceIte]
        exact ih

theorem mem_setChild {c : α} {t : Trie α} {cs : List (α × Trie α)} {p : α × Trie α}
    (hp : p ∈ setChild c t cs) : p = (c, t) ∨ p ∈ cs := by
  induction cs with
  | nil =>
    simp only [setChild, List.mem_singleton] at hp
    exact Or.inl hp
  | cons hd tl ih =>
    rcases hd with ⟨k, t'⟩
    simp only [setChild] at hp
    split at hp
    · rename_i heq
      subst heq
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htl)
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inr List.mem_cons_self
      · rcases ih htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem mem_removeChild {c : α} {cs : List (α × Trie α)} {p : α × Trie α}
    (hp : p ∈ removeChild c cs) : p ∈ cs := by
  induction cs with
  | nil => simp [removeChild] at hp
  | cons hd tl ih =>
    rcases hd with ⟨k, t'⟩
    simp only [removeChild] at hp
    split at hp
    · exact List.mem_cons_of_mem _ (ih hp)
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htl)

theorem setChild_ne_nil (c : α) (t : Trie α) (cs : List (α × Trie α)) :
    setChild c t cs ≠ [] := by
  cases cs with
  | nil => simp [setChild]
  | cons hd tl =>
    rcases hd with ⟨k, t'⟩
    simp only [setChild]
    split <;> simp

/-! ### Theorem 1: Exact Insertion Semantics -/

theorem member_empty (u : List α) : member (empty : Trie α) u = false := by
  cases u <;> simp [empty, member, lookupChild]

theorem member_of_isEmpty {t : Trie α} (he : isEmpty t = true) (u : List α) :
    member t u = false := by
  cases t with
  | node isEnd cs =>
    cases isEnd with
    | true => simp [isEmpty] at he
    | false =>
      cases cs with
      | nil => exact member_empty u
      | cons _ _ => simp [isEmpty] at he

/-- **Exact Insertion Semantics**: `u` is a member of `insert w t` if and only if
    `u = w` or `u` was already a member of `t`. -/
theorem member_insert (w u : List α) (t : Trie α) :
    member (insert w t) u = true ↔ u = w ∨ member t u = true := by
  induction w generalizing t u with
  | nil =>
    cases t with
    | node isEnd cs =>
      cases u with
      | nil => simp [insert, member]
      | cons a rest => simp [insert, member]
  | cons c rest ih =>
    cases t with
    | node isEnd cs =>
      cases u with
      | nil => simp [insert, member]
      | cons a urest =>
        simp only [insert, member, lookupChild_setChild]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte]
          rw [ih urest ((lookupChild a cs).getD empty)]
          cases hlu : lookupChild a cs with
          | none =>
            simp [member_empty]
          | some child =>
            simp
        · simp only [hac, ↓reduceIte]
          constructor
          · intro h; exact Or.inr h
          · intro h
            rcases h with heq | hmem
            · exact absurd (List.cons.inj heq).1 hac
            · exact hmem

/-! ### Theorem 2: Exact Deletion Semantics -/

/-- **Exact Deletion Semantics**: `u` is a member of `delete w t` if and only if
    `u ≠ w` and `u` was a member of `t`. -/
theorem member_delete (w u : List α) (t : Trie α) :
    member (delete w t) u = true ↔ u ≠ w ∧ member t u = true := by
  induction w generalizing t u with
  | nil =>
    cases t with
    | node isEnd cs =>
      cases u with
      | nil => simp [delete, member]
      | cons a rest => simp [delete, member]
  | cons c rest ih =>
    cases t with
    | node isEnd cs =>
      cases u with
      | nil =>
        simp only [delete]
        cases hlu : lookupChild c cs with
        | none => simp [member]
        | some child =>
          simp only []
          split <;> simp [member]
      | cons a urest =>
        simp only [delete]
        cases hlu : lookupChild c cs with
        | none =>
          simp only [member]
          by_cases hac : a = c
          · subst hac
            simp [hlu]
          · have hne : a :: urest ≠ c :: rest := fun h => hac (List.cons.inj h).1
            simp [hne]
        | some child =>
          simp only []
          split
          · rename_i hemp
            simp only [member, lookupChild_removeChild]
            by_cases hac : a = c
            · subst hac
              simp only [↓reduceIte, Bool.false_eq_true, false_iff, hlu]
              intro ⟨hne, hmem⟩
              have hurest : urest ≠ rest := fun h => hne (by rw [h])
              have hdel : member (delete rest child) urest = true :=
                (ih urest child).mpr ⟨hurest, hmem⟩
              rw [member_of_isEmpty hemp urest] at hdel
              exact Bool.false_ne_true hdel
            · simp only [hac, ↓reduceIte]
              have hne : a :: urest ≠ c :: rest := fun h => hac (List.cons.inj h).1
              simp [hne]
          · simp only [member, lookupChild_setChild]
            by_cases hac : a = c
            · subst hac
              simp only [↓reduceIte, hlu]
              rw [ih urest child]
              constructor
              · intro ⟨hne, hmem⟩
                exact ⟨fun h => hne (List.cons.inj h).2, hmem⟩
              · intro ⟨hne, hmem⟩
                exact ⟨fun h => hne (by rw [h]), hmem⟩
            · simp only [hac, ↓reduceIte]
              have hne : a :: urest ≠ c :: rest := fun h => hac (List.cons.inj h).1
              simp [hne]

/-! ### Pruned Invariant Preservation -/

omit [DecidableEq α] in
theorem pruned_empty : Pruned (empty : Trie α) :=
  Pruned.node false [] (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem isEmpty_insert (w : List α) (t : Trie α) :
    isEmpty (insert w t) = false := by
  cases w with
  | nil =>
    cases t with
    | node _ _ => simp [insert, isEmpty]
  | cons c rest =>
    cases t with
    | node isEnd cs =>
      simp only [insert]
      have hne : setChild c (insert rest ((lookupChild c cs).getD empty)) cs ≠ [] :=
        setChild_ne_nil _ _ _
      cases isEnd <;> cases hcs : setChild c (insert rest ((lookupChild c cs).getD empty)) cs with
      | nil => exact absurd hcs hne
      | cons _ _ => simp [isEmpty]

theorem pruned_insert (w : List α) (t : Trie α) (hp : Pruned t) :
    Pruned (insert w t) := by
  induction w generalizing t with
  | nil =>
    cases hp with
    | node isEnd cs hne hsub =>
      exact Pruned.node true cs hne hsub
  | cons c rest ih =>
    cases hp with
    | node isEnd cs hne hsub =>
      simp only [insert]
      have hchild_pruned : Pruned ((lookupChild c cs).getD empty) := by
        cases hlu : lookupChild c cs with
        | none => exact pruned_empty
        | some child => exact hsub (c, child) (lookupChild_mem hlu)
      have hins_pruned : Pruned (insert rest ((lookupChild c cs).getD empty)) :=
        ih _ hchild_pruned
      have hins_ne : isEmpty (insert rest ((lookupChild c cs).getD empty)) = false :=
        isEmpty_insert rest _
      refine Pruned.node isEnd _ (fun p hp => ?_) (fun p hp => ?_)
      · rcases mem_setChild hp with rfl | hmem
        · exact hins_ne
        · exact hne p hmem
      · rcases mem_setChild hp with rfl | hmem
        · exact hins_pruned
        · exact hsub p hmem

theorem pruned_delete (w : List α) (t : Trie α) (hp : Pruned t) :
    Pruned (delete w t) := by
  induction w generalizing t with
  | nil =>
    cases hp with
    | node isEnd cs hne hsub =>
      exact Pruned.node false cs hne hsub
  | cons c rest ih =>
    cases hp with
    | node isEnd cs hne hsub =>
      simp only [delete]
      cases hlu : lookupChild c cs with
      | none => exact Pruned.node isEnd cs hne hsub
      | some child =>
        have hchild_pruned : Pruned child := hsub (c, child) (lookupChild_mem hlu)
        have hdel_pruned : Pruned (delete rest child) := ih child hchild_pruned
        simp only []
        split
        · exact Pruned.node isEnd _
            (fun p hp => hne p (mem_removeChild hp))
            (fun p hp => hsub p (mem_removeChild hp))
        · rename_i hne_del
          have hne_false : isEmpty (delete rest child) = false := by
            cases h : isEmpty (delete rest child) with
            | false => rfl
            | true => exact absurd h hne_del
          refine Pruned.node isEnd _ (fun p hp => ?_) (fun p hp => ?_)
          · rcases mem_setChild hp with rfl | hmem
            · exact hne_false
            · exact hne p hmem
          · rcases mem_setChild hp with rfl | hmem
            · exact hdel_pruned
            · exact hsub p hmem

/-! ### Theorem 3: Exact Prefix Characterization -/

/-- Every non-empty pruned trie contains at least one word. -/
theorem exists_member_of_not_isEmpty {t : Trie α} (hp : Pruned t) (hne : isEmpty t = false) :
    ∃ s, member t s = true := by
  induction hp with
  | node isEnd cs hcs_ne _ ih =>
    cases isEnd with
    | true =>
      exact ⟨[], rfl⟩
    | false =>
      cases cs with
      | nil => simp [isEmpty] at hne
      | cons hd tl =>
        rcases hd with ⟨k, child⟩
        have hhd_mem : (k, child) ∈ (k, child) :: tl := List.mem_cons_self
        have hchild_ne : isEmpty child = false := hcs_ne (k, child) hhd_mem
        rcases ih (k, child) hhd_mem hchild_ne with ⟨s, hs⟩
        refine ⟨k :: s, ?_⟩
        simp [member, lookupChild, hs]

/-- **Exact Prefix Characterization**: For every pruned trie `t` and prefix `p`,
    `hasPrefix p t = true` if and only if there exists a suffix `s` such that
    `p ++ s` is stored in `t`. -/
theorem hasPrefix_iff_exists_suffix {t : Trie α} (hp : Pruned t) (p : List α) :
    hasPrefix p t = true ↔ ∃ s, member t (p ++ s) = true := by
  induction p generalizing t with
  | nil =>
    simp only [hasPrefix, List.nil_append]
    constructor
    · intro h
      have hne : isEmpty t = false := by
        cases he : isEmpty t with
        | false => rfl
        | true => simp [he] at h
      exact exists_member_of_not_isEmpty hp hne
    · intro ⟨s, hs⟩
      cases he : isEmpty t with
      | false => rfl
      | true =>
        rw [member_of_isEmpty he s] at hs
        exact absurd hs Bool.false_ne_true
  | cons c rest ih =>
    cases hp with
    | node isEnd cs _ hsub =>
      simp only [hasPrefix, List.cons_append, member]
      cases hlu : lookupChild c cs with
      | none =>
        simp
      | some child =>
        exact ih (hsub (c, child) (lookupChild_mem hlu))

end Operations

#print axioms member_insert
#print axioms member_delete
#print axioms pruned_empty
#print axioms pruned_insert
#print axioms pruned_delete
#print axioms hasPrefix_iff_exists_suffix

end Algorithms.TriePrefixTree
