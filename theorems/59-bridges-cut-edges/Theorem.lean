/-
  Theorem 59: Bridges (Cut-Edges) — Cycle Dichotomy & Tarjan Low-Link Criterion
  (Tarjan 1974)

  Formalizes finite undirected simple graphs on `Fin n`, walks, simple paths,
  simple cycles, bridges (`IsBridge G u v`), the Bridge-Cycle Dichotomy,
  and Tarjan's DFS low-link bridge criterion (`low(v) > disc(u) => IsBridge G u v`).

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.BridgesCutEdges

/-- A finite undirected simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Same unordered pair `{x, y} = {u, v}`. -/
def SameUndirectedEdge {n : Nat} (x y u v : Fin n) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem SameUndirectedEdge.symm {n : Nat} {x y u v : Fin n}
    (h : SameUndirectedEdge x y u v) : SameUndirectedEdge y x u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem SameUndirectedEdge.trans {n : Nat} {a b c d e f : Fin n}
    (h1 : SameUndirectedEdge a b c d) (h2 : SameUndirectedEdge c d e f) :
    SameUndirectedEdge a b e f := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact h2.symm

theorem SameUndirectedEdge.comm {n : Nat} {a b c d : Fin n}
    (h : SameUndirectedEdge a b c d) : SameUndirectedEdge c d a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Remove the undirected edge `{u, v}` from `G`. -/
def removeEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) : SimpleGraph n where
  adj x y := G.adj x y ∧ ¬ SameUndirectedEdge x y u v
  symm x y h := ⟨G.symm x y h.1, fun hs => h.2 hs.symm⟩
  loopless x h := G.loopless x h.1

/-- Undirected reachability in `G`. -/
inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v → Reachable G v w → Reachable G u w

theorem Reachable.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih =>
    exact Reachable.trans ih (Reachable.step (G.symm _ _ hadj) (Reachable.refl _))

/-- An edge `{u, v}` is a bridge (cut-edge) of `G` if `G.adj u v` and removing `{u, v}` disconnects `u` and `v`. -/
def IsBridge {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  G.adj u v ∧ ¬ Reachable (removeEdge G u v) u v

/-! ### List Helpers for Walks -/

private theorem getLast?_append_cons {α : Type} (A : List α) (x : α) (B : List α) :
    (A ++ x :: B).getLast? = (x :: B).getLast? := by
  induction A with
  | nil => rfl
  | cons a A' ih =>
    simp only [List.cons_append]
    have hne : A' ++ x :: B ≠ [] := by
      cases A' <;> simp
    rw [List.getLast?_cons_of_ne_nil hne, ih]

private theorem mem_of_getLast?_eq {α : Type} :
    ∀ {L : List α} {x : α}, L.getLast? = some x → x ∈ L
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; subst h; exact List.mem_cons_self ..
  | a :: b :: rest, x, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem a (mem_of_getLast?_eq h)

/-! ### Walks, Simple Paths, and Simple Cycles -/

/-- A list of vertices forms a valid walk in `G`. -/
def IsWalk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.adj a b ∧ IsWalk G (b :: rest)

theorem isWalk_mono {n : Nat} {G₁ G₂ : SimpleGraph n}
    (hsub : ∀ x y, G₁.adj x y → G₂.adj x y) :
    ∀ p, IsWalk G₁ p → IsWalk G₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => ⟨hsub a b hab, isWalk_mono hsub (b :: rest) hrest⟩

theorem isWalk_append_left {n : Nat} {G : SimpleGraph n} :
    ∀ (A B : List (Fin n)), IsWalk G (A ++ B) → IsWalk G A
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: rest, B, ⟨hab, hrest⟩ => ⟨hab, isWalk_append_left (b :: rest) B hrest⟩

theorem isWalk_append_right {n : Nat} {G : SimpleGraph n} :
    ∀ (A B : List (Fin n)), IsWalk G (A ++ B) → IsWalk G B
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, ⟨_, hrest⟩ => hrest
  | _ :: b :: rest, B, ⟨_, hrest⟩ => isWalk_append_right (b :: rest) B hrest

theorem isWalk_append_join {n : Nat} {G : SimpleGraph n} :
    ∀ (A : List (Fin n)) (x : Fin n) (B : List (Fin n)),
      IsWalk G (A ++ [x]) → IsWalk G (x :: B) → IsWalk G (A ++ x :: B)
  | [], _, _, _, hB => hB
  | [_], _, _, ⟨hax, _⟩, hB => ⟨hax, hB⟩
  | _ :: b :: rest, x, B, ⟨hab, hrest⟩, hB =>
    ⟨hab, isWalk_append_join (b :: rest) x B hrest hB⟩

theorem isWalk_head_to_last_reachable {n : Nat} {G : SimpleGraph n} :
    ∀ (p : List (Fin n)) (u v : Fin n),
      IsWalk G p → p.head? = some u → p.getLast? = some v → Reachable G u v
  | [], _, _, _, h, _ => by simp at h
  | [a], u, v, _, hh, hl => by
    simp at hh hl
    subst hh; subst hl
    exact Reachable.refl a
  | a :: b :: rest, u, v, ⟨hab, hrest⟩, hh, hl => by
    simp only [List.head?, Option.some.injEq] at hh
    subst hh
    have hl' : (b :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hl
    exact Reachable.step hab (isWalk_head_to_last_reachable (b :: rest) b v hrest rfl hl')

/-- Convert reachability into an explicit vertex walk. -/
theorem reachable_to_walk {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : Reachable G u v) :
    ∃ p : List (Fin n), IsWalk G p ∧ p.head? = some u ∧ p.getLast? = some v := by
  induction h with
  | refl a =>
    exact ⟨[a], trivial, rfl, rfl⟩
  | @step a b c hab _ ih =>
    rcases ih with ⟨p, hwalk, hhead, hlast⟩
    cases p with
    | nil => simp at hhead
    | cons x rest =>
      simp only [List.head?, Option.some.injEq] at hhead
      subst hhead
      refine ⟨a :: x :: rest, ⟨hab, hwalk⟩, rfl, ?_⟩
      simpa [List.getLast?_cons_cons] using hlast

/-- A list that is not `Nodup` contains a repeated element `x`. -/
private theorem exists_dup_split {α : Type} :
    ∀ (L : List α), ¬ L.Nodup → ∃ A x B C, L = A ++ x :: B ++ x :: C := by
  intro L
  induction L with
  | nil => intro h; exact False.elim (h List.nodup_nil)
  | cons a rest ih =>
    intro hnd
    by_cases ha : a ∈ rest
    · rcases List.append_of_mem ha with ⟨B, C, rfl⟩
      exact ⟨[], a, B, C, rfl⟩
    · have hnd_rest : ¬ rest.Nodup := fun hr => hnd (List.nodup_cons.mpr ⟨ha, hr⟩)
      rcases ih hnd_rest with ⟨A, x, B, C, rfl⟩
      exact ⟨a :: A, x, B, C, rfl⟩

/-- A simple path in `G` from `u` to `v`. -/
def IsSimplePath {n : Nat} (G : SimpleGraph n) (u v : Fin n) (p : List (Fin n)) : Prop :=
  IsWalk G p ∧ p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v

/-- Loop-erasure: every walk from `u` to `v` can be shortened to a simple (`Nodup`) path. -/
theorem walk_to_simplePath {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    ∀ (k : Nat) (p : List (Fin n)), p.length ≤ k →
      IsWalk G p → p.head? = some u → p.getLast? = some v →
      ∃ q : List (Fin n), IsSimplePath G u v q := by
  intro k
  induction k with
  | zero =>
    intro p hlen _ hh _
    cases p with
    | nil => simp at hh
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hlen hwalk hh hl
    by_cases hnd : p.Nodup
    · exact ⟨p, hwalk, hnd, hh, hl⟩
    · rcases exists_dup_split p hnd with ⟨A, x, B, C, rfl⟩
      have hshort_len : (A ++ x :: C).length ≤ k := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hwalk_A : IsWalk G (A ++ [x]) := by
        have h1 : A ++ x :: B ++ x :: C = (A ++ [x]) ++ (B ++ x :: C) := by
          simp [List.append_assoc]
        rw [h1] at hwalk
        exact isWalk_append_left (A ++ [x]) (B ++ x :: C) hwalk
      have hwalk_C : IsWalk G (x :: C) := by
        have h1 : A ++ x :: B ++ x :: C = (A ++ x :: B) ++ (x :: C) := by
          simp [List.append_assoc]
        rw [h1] at hwalk
        exact isWalk_append_right (A ++ x :: B) (x :: C) hwalk
      have hwalk' : IsWalk G (A ++ x :: C) := isWalk_append_join A x C hwalk_A hwalk_C
      have hh' : (A ++ x :: C).head? = some u := by
        cases A with
        | nil => simpa using hh
        | cons a A' => simpa using hh
      have hl' : (A ++ x :: C).getLast? = some v := by
        have h1 : (A ++ x :: B ++ x :: C).getLast? = (x :: C).getLast? := by
          have h2 : A ++ x :: B ++ x :: C = (A ++ x :: B) ++ (x :: C) := by
            simp [List.append_assoc]
          rw [h2, getLast?_append_cons]
        rw [getLast?_append_cons, ← h1]
        exact hl
      exact ih (A ++ x :: C) hshort_len hwalk' hh' hl'

/-- A simple cycle in `G`: a `Nodup` walk of length ≥ 3 whose last vertex is adjacent to its head. -/
def IsSimpleCycle {n : Nat} (G : SimpleGraph n) (c : List (Fin n)) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ IsWalk G c ∧
  ∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ G.adj b a

/-- An undirected edge `{u, v}` lies on cycle `c` (either as a consecutive pair or as the closing edge). -/
def EdgeOnCycle {n : Nat} (u v : Fin n) (c : List (Fin n)) : Prop :=
  (∃ A x y B, c = A ++ x :: y :: B ∧ SameUndirectedEdge x y u v) ∨
  (∃ a b, c.head? = some a ∧ c.getLast? = some b ∧ SameUndirectedEdge b a u v)

/-- Helper: in a `Nodup` list `A ++ B`, no element of `A` equals any element of `B`. -/
private theorem nodup_append_ne {α : Type} {A B : List α} (hnd : (A ++ B).Nodup)
    {x y : α} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  (List.nodup_append.mp hnd).2.2 x hx y hy

/-- Helper: if a walk `p` does not contain `{u, v}` as any consecutive edge, it is a walk in `removeEdge G u v`. -/
private theorem isWalk_removeEdge_of_no_edge {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    ∀ p : List (Fin n), IsWalk G p →
      (∀ A x y B, p = A ++ x :: y :: B → ¬ SameUndirectedEdge x y u v) →
      IsWalk (removeEdge G u v) p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩, hno => by
    refine ⟨⟨hab, hno [] a b rest rfl⟩, isWalk_removeEdge_of_no_edge (b :: rest) hrest ?_⟩
    intro A x y B heq
    exact hno (a :: A) x y B (by simp [heq])

/-- Helper: in a `Nodup` list of length ≥ 3, head and last cannot be a consecutive pair `(head, last)`. -/
private theorem nodup_head_last_not_consecutive {α : Type} {A B : List α} {x y : α}
    (hlen : 3 ≤ (A ++ x :: y :: B).length)
    (hnd : (A ++ x :: y :: B).Nodup)
    (hh : (A ++ x :: y :: B).head? = some x)
    (hl : (A ++ x :: y :: B).getLast? = some y) : False := by
  have hA_nil : A = [] := by
    cases A with
    | nil => rfl
    | cons a₀ A' =>
      simp only [List.cons_append, List.head?, Option.some.injEq] at hh
      subst hh
      exact False.elim ((List.nodup_cons.mp hnd).1 (List.mem_append_right _ (List.mem_cons_self ..)))
  have hB_nil : B = [] := by
    subst hA_nil
    cases B with
    | nil => rfl
    | cons b₀ B' =>
      have hy_not : y ∉ b₀ :: B' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      have h1 : (x :: y :: b₀ :: B').getLast? = (b₀ :: B').getLast? := by
        simp [List.getLast?_cons_cons]
      simp only [List.nil_append] at hl
      rw [h1] at hl
      exact False.elim (hy_not (mem_of_getLast?_eq hl))
  subst hA_nil; subst hB_nil
  simp at hlen

/--
  **Theorem 1 (Bridge-Cycle Dichotomy):**
  An edge `{u, v}` of `G` (`G.adj u v`) is a bridge if and only if `{u, v}` does not
  lie on any simple cycle of `G`.
-/
theorem isBridge_iff_no_simple_cycle {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v) :
    IsBridge G u v ↔ ¬ ∃ c : List (Fin n), IsSimpleCycle G c ∧ EdgeOnCycle u v c := by
  constructor
  · -- Direction (→): if `{u, v}` is a bridge, no simple cycle contains `{u, v}`
    intro ⟨_, hdis⟩ ⟨c, ⟨hlen, hnd, hwalk, a, b, hha, hlb, hba⟩, hon⟩
    apply hdis
    rcases hon with ⟨A, x, y, B, rfl, hsame⟩ | ⟨a', b', hha', hlb', hsame⟩
    · -- Case 1: `{u, v}` is a consecutive edge `(x, y)` in `c = A ++ x :: y :: B`
      have hwalk_yB : IsWalk G (y :: B) := by
        have h1 : A ++ x :: y :: B = (A ++ [x]) ++ (y :: B) := by simp [List.append_assoc]
        rw [h1] at hwalk
        exact isWalk_append_right (A ++ [x]) (y :: B) hwalk
      have hwalk_Ax : IsWalk G (A ++ [x]) := by
        have h1 : A ++ x :: y :: B = (A ++ [x]) ++ (y :: B) := by simp [List.append_assoc]
        rw [h1] at hwalk
        exact isWalk_append_left (A ++ [x]) (y :: B) hwalk
      have hx_not_yB : x ∉ y :: B := by
        have h1 : (A ++ [x] ++ (y :: B)).Nodup := by simpa [List.append_assoc] using hnd
        intro hx
        exact nodup_append_ne h1 (List.mem_append_right _ (List.mem_cons_self ..)) hx rfl
      have hy_not_Ax : y ∉ A ++ [x] := by
        have h1 : (A ++ [x] ++ (y :: B)).Nodup := by simpa [List.append_assoc] using hnd
        intro hy
        exact nodup_append_ne h1 hy (List.mem_cons_self ..) rfl
      -- Neither `y :: B` nor `A ++ [x]` uses edge `{u, v}` (= `{x, y}`)
      have hwalk_yB' : IsWalk (removeEdge G u v) (y :: B) := by
        refine isWalk_removeEdge_of_no_edge (y :: B) hwalk_yB ?_
        intro P p q Q heq hpq
        have hp_mem : p ∈ y :: B := by rw [heq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have hq_mem : q ∈ y :: B := by
          rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem p (List.mem_cons_self ..))
        have hpq_xy : SameUndirectedEdge p q x y := hpq.trans hsame.comm
        rcases hpq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_not_yB hp_mem
        · exact hx_not_yB hq_mem
      have hwalk_Ax' : IsWalk (removeEdge G u v) (A ++ [x]) := by
        refine isWalk_removeEdge_of_no_edge (A ++ [x]) hwalk_Ax ?_
        intro P p q Q heq hpq
        have hp_mem : p ∈ A ++ [x] := by rw [heq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have hq_mem : q ∈ A ++ [x] := by
          rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem p (List.mem_cons_self ..))
        have hpq_xy : SameUndirectedEdge p q x y := hpq.trans hsame.comm
        rcases hpq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy_not_Ax hq_mem
        · exact hy_not_Ax hp_mem
      -- Closing edge `(b, a)` is not `{u, v}` because `c.length ≥ 3`
      have hba_ne : ¬ SameUndirectedEdge b a u v := by
        intro hba_same
        have hba_xy : SameUndirectedEdge b a x y := hba_same.trans hsame.comm
        rcases hba_xy with ⟨hbx, _⟩ | ⟨hby, hax⟩
        · have hb_mem : b ∈ y :: B := by
            have h1 : (A ++ x :: y :: B).getLast? = (y :: B).getLast? := by
              have h2 : A ++ x :: y :: B = (A ++ [x]) ++ (y :: B) := by simp [List.append_assoc]
              rw [h2, getLast?_append_cons]
            rw [h1] at hlb
            exact mem_of_getLast?_eq hlb
          exact hx_not_yB (hbx ▸ hb_mem)
        · exact nodup_head_last_not_consecutive hlen hnd (hax ▸ hha) (hby ▸ hlb)
      -- Assemble `y → b → a → x` in `removeEdge G u v`
      have hlast_yB : (y :: B).getLast? = some b := by
        have h1 : (A ++ x :: y :: B).getLast? = (y :: B).getLast? := by
          have h2 : A ++ x :: y :: B = (A ++ [x]) ++ (y :: B) := by simp [List.append_assoc]
          rw [h2, getLast?_append_cons]
        rw [← h1]; exact hlb
      have hhead_Ax : (A ++ [x]).head? = some a := by
        cases A with
        | nil => simpa using hha
        | cons a₀ A' => simpa using hha
      have hlast_Ax : (A ++ [x]).getLast? = some x := getLast?_append_cons A x []
      have hy_to_b : Reachable (removeEdge G u v) y b :=
        isWalk_head_to_last_reachable (y :: B) y b hwalk_yB' rfl hlast_yB
      have hb_to_a : Reachable (removeEdge G u v) b a :=
        Reachable.step ⟨hba, hba_ne⟩ (Reachable.refl a)
      have ha_to_x : Reachable (removeEdge G u v) a x :=
        isWalk_head_to_last_reachable (A ++ [x]) a x hwalk_Ax' hhead_Ax hlast_Ax
      have hy_to_x : Reachable (removeEdge G u v) y x :=
        Reachable.trans hy_to_b (Reachable.trans hb_to_a ha_to_x)
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hy_to_x.symm
      · exact hy_to_x
    · -- Case 2: `{u, v}` is the closing edge `(b, a)` of `c`
      have ha_eq : a' = a := by rw [hha] at hha'; exact (Option.some.inj hha').symm
      have hb_eq : b' = b := by rw [hlb] at hlb'; exact (Option.some.inj hlb').symm
      rw [ha_eq, hb_eq] at hsame
      have hwalk' : IsWalk (removeEdge G u v) c := by
        refine isWalk_removeEdge_of_no_edge c hwalk ?_
        intro A x y B heq hpq
        have hxy_ab : SameUndirectedEdge x y a b := (hpq.trans hsame.comm).symm.symm |> fun h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        rw [heq] at hlen hnd hha hlb
        rcases hxy_ab with ⟨hxa, hyb⟩ | ⟨_, hya⟩
        · exact nodup_head_last_not_consecutive hlen hnd (hxa ▸ hha) (hyb ▸ hlb)
        · cases A with
          | nil =>
            simp only [List.nil_append, List.head?, Option.some.injEq] at hha
            have hxy_eq : x = y := hha.trans hya.symm
            exact (List.nodup_cons.mp hnd).1 (hxy_eq ▸ List.mem_cons_self ..)
          | cons a₀ A' =>
            simp only [List.cons_append, List.head?, Option.some.injEq] at hha
            have ha₀_eq : a₀ = y := hha.trans hya.symm
            exact (List.nodup_cons.mp hnd).1
              (ha₀_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem x (List.mem_cons_self ..)))
      have ha_to_b : Reachable (removeEdge G u v) a b :=
        isWalk_head_to_last_reachable c a b hwalk' hha hlb
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha_to_b.symm
      · exact ha_to_b
  · -- Direction (←): if no simple cycle contains `{u, v}`, then `{u, v}` is a bridge
    intro hnocyc
    refine ⟨huv, fun hreach => ?_⟩
    rcases reachable_to_walk hreach with ⟨p, hwalk, hh, hl⟩
    rcases walk_to_simplePath p.length p (Nat.le_refl _) hwalk hh hl with
      ⟨q, hq_walk, hq_nd, hq_h, hq_l⟩
    have hq_len : 3 ≤ q.length := by
      cases q with
      | nil => simp at hq_h
      | cons x rest =>
        simp only [List.head?, Option.some.injEq] at hq_h
        subst hq_h
        cases rest with
        | nil =>
          simp only [List.getLast?, Option.some.injEq] at hq_l
          subst hq_l
          exact False.elim (G.loopless x huv)
        | cons y rest2 =>
          cases rest2 with
          | nil =>
            simp only [List.getLast?, Option.some.injEq] at hq_l
            subst hq_l
            exact False.elim (hq_walk.1.2 (Or.inl ⟨rfl, rfl⟩))
          | cons z rest3 =>
            simp
    have hq_walk_G : IsWalk G q :=
      isWalk_mono (G₁ := removeEdge G u v) (G₂ := G) (fun _ _ h => h.1) q hq_walk
    have hcyc : IsSimpleCycle G q :=
      ⟨hq_len, hq_nd, hq_walk_G, u, v, hq_h, hq_l, G.symm u v huv⟩
    have hon : EdgeOnCycle u v q :=
      Or.inr ⟨u, v, hq_h, hq_l, Or.inr ⟨rfl, rfl⟩⟩
    exact hnocyc ⟨q, hcyc, hon⟩

/-! ### Tarjan's DFS Low-Link Criterion for Bridges -/

/--
  **Subtree Cut Bridge Criterion:**
  If `G.adj u v` and `S` is a vertex set (e.g., the DFS subtree `S_v` rooted at `v`)
  with `S v`, `¬ S u`, and NO edge of `G` other than `{u, v}` connects `S` to `¬ S`,
  then `{u, v}` is a bridge of `G`.
-/
theorem tarjan_subtree_cut_bridge {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v) (S : Fin n → Prop)
    (hSv : S v) (hSu : ¬ S u)
    (hcut : ∀ x y, G.adj x y → S x → ¬ S y → SameUndirectedEdge x y u v) :
    IsBridge G u v := by
  refine ⟨huv, fun hreach => ?_⟩
  have hstay : ∀ {a b}, Reachable (removeEdge G u v) a b → S a → S b := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @step x y z hxy _ ih =>
      intro hSx
      have hSy : S y := Classical.byContradiction fun hnotSy =>
        hxy.2 (hcut x y hxy.1 hSx hnotSy)
      exact ih hSy
  exact hSu (hstay hreach.symm hSv)

/--
  **Theorem 2 (Tarjan's Low-Link Bridge Soundness, Tarjan 1974):**
  Let `disc : Fin n → Nat` be DFS discovery times, `(u, v)` a DFS tree edge
  with subtree `S_v` (`S_v v` and `¬ S_v u`), and `low_v : Nat` a low-link value
  for `v` satisfying:
  1. **DFS Undirected Ancestor Property:** Every non-tree edge `(x, y)` leaving
     the subtree `S_v` (`S_v x`, `¬ S_v y`, `¬ SameUndirectedEdge x y u v`)
     reaches an ancestor `y` of `u`, hence `disc y ≤ disc u`.
  2. **Low-Link Bound:** For every such non-tree edge `(x, y)` leaving `S_v`,
     `low_v ≤ disc y`.
  Then if `low_v > disc u` (`disc u < low_v`), `(u, v)` is a bridge of `G`!
-/
theorem tarjan_lowlink_bridge {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v)
    (disc : Fin n → Nat)
    (S_v : Fin n → Prop)
    (low_v : Nat)
    (hSv : S_v v)
    (hSu : ¬ S_v u)
    (h_dfs_ancestor : ∀ x y, G.adj x y → S_v x → ¬ S_v y →
      ¬ SameUndirectedEdge x y u v → disc y ≤ disc u)
    (h_low_bound : ∀ x y, G.adj x y → S_v x → ¬ S_v y →
      ¬ SameUndirectedEdge x y u v → low_v ≤ disc y)
    (h_low_gt : disc u < low_v) :
    IsBridge G u v := by
  refine tarjan_subtree_cut_bridge G huv S_v hSv hSu ?_
  intro x y hxy hSx hnotSy
  exact Classical.byContradiction fun hne => by
    have h1 := h_dfs_ancestor x y hxy hSx hnotSy hne
    have h2 := h_low_bound x y hxy hSx hnotSy hne
    omega

#print axioms Algorithms.BridgesCutEdges.isBridge_iff_no_simple_cycle
#print axioms Algorithms.BridgesCutEdges.tarjan_subtree_cut_bridge
#print axioms Algorithms.BridgesCutEdges.tarjan_lowlink_bridge

end Algorithms.BridgesCutEdges
