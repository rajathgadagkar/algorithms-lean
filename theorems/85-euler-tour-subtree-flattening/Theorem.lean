/-
  Theorem 85: Tree Euler Tour Flattening & Subtree-Interval Bijection
              (Tarjan–Vishkin 1984)

  Pure Lean 4 formalization with zero external dependencies (zero imports).

  Main results:
  1. `tin_le_tout`: For every node `u` in a unique-ID tree `t`, `tin t u ≤ tout t u`.
  2. `interval_size_eq_subtree_size`: For every subtree `s` of `t` with root `u`,
     `tout t u - tin t u + 1 = s.size`.
  3. `euler_parenthesis_nesting`: For any two nodes `u, v` in `t`, their Euler tour
     intervals `[tin u, tout u]` and `[tin v, tout v]` are either strictly disjoint
     or one is nested inside the other.
  4. `inSubtree_iff_interval`: For any two nodes `u, v` in `t`, `v` lies in the
     subtree of `u` if and only if `tin t u ≤ tin t v ∧ tout t v ≤ tout t u`
     (equivalently `tin t u ≤ tin t v ∧ tin t v ≤ tout t u`).
-/

namespace Algorithms.EulerTourSubtreeFlattening

/-! ### 1. Finite Rooted Trees, Preorder Nodes, and Subtree Relation -/

inductive Tree (α : Type) where
  | node (val : α) (children : List (Tree α)) : Tree α

def Tree.root {α : Type} : Tree α → α
  | .node v _ => v

mutual
  def Tree.nodes {α : Type} : Tree α → List α
    | .node v cs => v :: forestNodes cs

  def forestNodes {α : Type} : List (Tree α) → List α
    | [] => []
    | t :: ts => t.nodes ++ forestNodes ts
end

def Tree.size {α : Type} (t : Tree α) : Nat := t.nodes.length

def forestSize {α : Type} (ts : List (Tree α)) : Nat := (forestNodes ts).length

theorem Tree.size_pos {α : Type} (t : Tree α) : 0 < t.size := by
  cases t with
  | node v cs => simp [Tree.size, Tree.nodes]

theorem Tree.root_mem_nodes {α : Type} (t : Tree α) : t.root ∈ t.nodes := by
  cases t with
  | node v cs => simp [Tree.root, Tree.nodes]

theorem forestSize_nil {α : Type} : forestSize ([] : List (Tree α)) = 0 := rfl

theorem forestSize_cons {α : Type} (t : Tree α) (ts : List (Tree α)) :
    forestSize (t :: ts) = t.size + forestSize ts := by
  simp [forestSize, Tree.size, forestNodes, List.length_append]

theorem Tree.size_node {α : Type} (v : α) (cs : List (Tree α)) :
    (Tree.node v cs).size = 1 + forestSize cs := by
  simp [Tree.size, forestSize, Tree.nodes]
  omega

/-- `SubtreeOf s t` means `s` is a subtree of `t` (either `s = t` or a subtree of some child). -/
inductive SubtreeOf {α : Type} : Tree α → Tree α → Prop where
  | refl (t : Tree α) : SubtreeOf t t
  | child {s c : Tree α} {v : α} {cs : List (Tree α)}
      (hc : c ∈ cs) (hsub : SubtreeOf s c) : SubtreeOf s (.node v cs)

theorem mem_forestNodes_of_mem {α : Type} {c : Tree α} {cs : List (Tree α)}
    (hc : c ∈ cs) {x : α} (hx : x ∈ c.nodes) : x ∈ forestNodes cs := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    simp only [forestNodes, List.mem_append]
    rcases List.mem_cons.mp hc with rfl | has
    · exact Or.inl hx
    · exact Or.inr (ih has)

theorem exists_mem_of_mem_forestNodes {α : Type} {cs : List (Tree α)} {x : α}
    (hx : x ∈ forestNodes cs) : ∃ c ∈ cs, x ∈ c.nodes := by
  induction cs with
  | nil => cases hx
  | cons a as ih =>
    simp only [forestNodes, List.mem_append] at hx
    rcases hx with ha | has
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · rcases ih has with ⟨c, hc, hxc⟩
      exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩

theorem SubtreeOf.nodes_subset {α : Type} {s t : Tree α} (h : SubtreeOf s t) :
    ∀ x, x ∈ s.nodes → x ∈ t.nodes := by
  induction h with
  | refl => intro _ hx; exact hx
  | child hc _ ih =>
    intro x hx
    simp only [Tree.nodes]
    exact List.mem_cons_of_mem _ (mem_forestNodes_of_mem hc (ih x hx))

/-- `v` is in the subtree of `u` inside `t`. -/
def InSubtree {α : Type} (t : Tree α) (u v : α) : Prop :=
  ∃ s : Tree α, SubtreeOf s t ∧ s.root = u ∧ v ∈ s.nodes

/-! ### 2. DFS Euler Tour Computation -/

mutual
  /-- Computes the list of `(node, tin, tout)` entries for `t` starting at `clock`,
      together with the next free timestamp `clock + t.size`. -/
  def eulerTourAux {α : Type} : Tree α → Nat → List (α × Nat × Nat) × Nat
    | .node v cs, clock =>
      let res := eulerForestAux cs (clock + 1)
      ((v, clock, res.2 - 1) :: res.1, res.2)

  def eulerForestAux {α : Type} : List (Tree α) → Nat → List (α × Nat × Nat) × Nat
    | [], clock => ([], clock)
    | t :: ts, clock =>
      let r₁ := eulerTourAux t clock
      let r₂ := eulerForestAux ts r₁.2
      (r₁.1 ++ r₂.1, r₂.2)
end

/-- Full Euler tour of `t` starting at timestamp `0`. -/
def eulerTour {α : Type} (t : Tree α) : List (α × Nat × Nat) :=
  (eulerTourAux t 0).1

/-- Look up the `(tin, tout)` pair for node `u` in an Euler tour entry list. -/
def lookupInterval {α : Type} [DecidableEq α] : List (α × Nat × Nat) → α → Nat × Nat
  | [], _ => (0, 0)
  | (x, a, b) :: rest, u => if x = u then (a, b) else lookupInterval rest u

def tin {α : Type} [DecidableEq α] (t : Tree α) (u : α) : Nat :=
  (lookupInterval (eulerTour t) u).1

def tout {α : Type} [DecidableEq α] (t : Tree α) (u : α) : Nat :=
  (lookupInterval (eulerTour t) u).2

/-! ### 3. Structural Properties of `eulerTourAux` and `eulerForestAux` -/

theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => exact ⟨List.nodup_nil, h, fun _ hx => by cases hx⟩
  | cons a as ih =>
    simp only [List.cons_append] at h
    have hnd := List.nodup_cons.mp h
    rcases ih hnd.2 with ⟨has, hl₂, hdisj⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append.mpr (Or.inl hm)), has⟩, hl₂, ?_⟩
    intro x hx hxl₂
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact hnd.1 (List.mem_append.mpr (Or.inr hxl₂))
    · exact hdisj x hxa hxl₂

theorem lookupInterval_eq_of_mem {α : Type} [DecidableEq α]
    {L : List (α × Nat × Nat)} (hnd : (L.map Prod.fst).Nodup)
    {u : α} {a b : Nat} (hmem : (u, a, b) ∈ L) :
    lookupInterval L u = (a, b) := by
  induction L with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨x, a', b'⟩
    simp only [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    simp only [lookupInterval]
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      simp
    · have hne : x ≠ u := by
        intro hxu
        subst hxu
        exact hnd'.1 (List.mem_map.mpr ⟨(x, a, b), hrest, rfl⟩)
      simp [hne, ih hnd'.2 hrest]

mutual
  theorem eulerTourAux_keys_and_end {α : Type} (t : Tree α) (clock : Nat) :
      (eulerTourAux t clock).1.map Prod.fst = t.nodes ∧
      (eulerTourAux t clock).2 = clock + t.size := by
    match t with
    | .node v cs =>
      have hcs := eulerForestAux_keys_and_end cs (clock + 1)
      simp only [eulerTourAux, Tree.nodes, Tree.size_node, List.map_cons]
      exact ⟨congrArg (v :: ·) hcs.1, by omega⟩

  theorem eulerForestAux_keys_and_end {α : Type} (ts : List (Tree α)) (clock : Nat) :
      (eulerForestAux ts clock).1.map Prod.fst = forestNodes ts ∧
      (eulerForestAux ts clock).2 = clock + forestSize ts := by
    match ts with
    | [] => simp [eulerForestAux, forestNodes, forestSize]
    | t :: ts' =>
      have ht := eulerTourAux_keys_and_end t clock
      have hts := eulerForestAux_keys_and_end ts' (eulerTourAux t clock).2
      simp only [eulerForestAux, forestNodes, forestSize_cons, List.map_append]
      exact ⟨by rw [ht.1, hts.1], by omega⟩
end

theorem mem_eulerTourAux_of_mem {α : Type} {t : Tree α} {clock : Nat} {u : α}
    (hu : u ∈ t.nodes) :
    ∃ a b, (u, a, b) ∈ (eulerTourAux t clock).1 := by
  have hkeys := (eulerTourAux_keys_and_end t clock).1
  rw [← hkeys] at hu
  rcases List.mem_map.mp hu with ⟨⟨x, a, b⟩, hmem, rfl⟩
  exact ⟨a, b, hmem⟩

theorem mem_nodes_of_mem_eulerTourAux {α : Type} {t : Tree α} {clock : Nat}
    {u : α} {a b : Nat} (h : (u, a, b) ∈ (eulerTourAux t clock).1) :
    u ∈ t.nodes := by
  rw [← (eulerTourAux_keys_and_end t clock).1]
  exact List.mem_map.mpr ⟨(u, a, b), h, rfl⟩

theorem mem_forestNodes_of_mem_eulerForestAux {α : Type} {ts : List (Tree α)} {clock : Nat}
    {u : α} {a b : Nat} (h : (u, a, b) ∈ (eulerForestAux ts clock).1) :
    u ∈ forestNodes ts := by
  rw [← (eulerForestAux_keys_and_end ts clock).1]
  exact List.mem_map.mpr ⟨(u, a, b), h, rfl⟩

mutual
  theorem eulerTourAux_bounds {α : Type} (t : Tree α) (clock : Nat)
      {u : α} {a b : Nat} (h : (u, a, b) ∈ (eulerTourAux t clock).1) :
      clock ≤ a ∧ a ≤ b ∧ b < clock + t.size := by
    match t with
    | .node v cs =>
      have hend := (eulerForestAux_keys_and_end cs (clock + 1)).2
      simp only [eulerTourAux, List.mem_cons] at h
      rcases h with heq | hcs
      · cases heq
        have hsz := Tree.size_node u cs
        have hpos := Tree.size_pos (Tree.node u cs)
        omega
      · have hb := eulerForestAux_bounds cs (clock + 1) hcs
        have hsz := Tree.size_node v cs
        omega

  theorem eulerForestAux_bounds {α : Type} (ts : List (Tree α)) (clock : Nat)
      {u : α} {a b : Nat} (h : (u, a, b) ∈ (eulerForestAux ts clock).1) :
      clock ≤ a ∧ a ≤ b ∧ b < clock + forestSize ts := by
    match ts with
    | [] => simp [eulerForestAux] at h
    | t :: ts' =>
      have ht_end := (eulerTourAux_keys_and_end t clock).2
      simp only [eulerForestAux, List.mem_append] at h
      rcases h with ht | hts
      · have hb := eulerTourAux_bounds t clock ht
        rw [forestSize_cons]
        omega
      · have hb := eulerForestAux_bounds ts' (eulerTourAux t clock).2 hts
        rw [forestSize_cons]
        omega
end

/-! ### 4. Parenthesis Nesting Property -/

/-- Two intervals `[a₁, b₁]` and `[a₂, b₂]` are either strictly disjoint or nested. -/
def DisjointOrNested (a₁ b₁ a₂ b₂ : Nat) : Prop :=
  b₁ < a₂ ∨ b₂ < a₁ ∨ (a₁ ≤ a₂ ∧ b₂ ≤ b₁) ∨ (a₂ ≤ a₁ ∧ b₁ ≤ b₂)

mutual
  theorem eulerTourAux_parenthesis {α : Type} (t : Tree α) (clock : Nat)
      {u v : α} {a₁ b₁ a₂ b₂ : Nat}
      (h₁ : (u, a₁, b₁) ∈ (eulerTourAux t clock).1)
      (h₂ : (v, a₂, b₂) ∈ (eulerTourAux t clock).1) :
      DisjointOrNested a₁ b₁ a₂ b₂ := by
    match t with
    | .node r cs =>
      have hend := (eulerForestAux_keys_and_end cs (clock + 1)).2
      have hsz := Tree.size_node r cs
      simp only [eulerTourAux, List.mem_cons] at h₁ h₂
      rcases h₁ with heq₁ | hcs₁
      · cases heq₁
        rcases h₂ with heq₂ | hcs₂
        · cases heq₂
          exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
        · have hb₂ := eulerForestAux_bounds cs (clock + 1) hcs₂
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · rcases h₂ with heq₂ | hcs₂
        · cases heq₂
          have hb₁ := eulerForestAux_bounds cs (clock + 1) hcs₁
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · exact eulerForestAux_parenthesis cs (clock + 1) hcs₁ hcs₂

  theorem eulerForestAux_parenthesis {α : Type} (ts : List (Tree α)) (clock : Nat)
      {u v : α} {a₁ b₁ a₂ b₂ : Nat}
      (h₁ : (u, a₁, b₁) ∈ (eulerForestAux ts clock).1)
      (h₂ : (v, a₂, b₂) ∈ (eulerForestAux ts clock).1) :
      DisjointOrNested a₁ b₁ a₂ b₂ := by
    match ts with
    | [] => simp [eulerForestAux] at h₁
    | t :: ts' =>
      have ht_end := (eulerTourAux_keys_and_end t clock).2
      simp only [eulerForestAux, List.mem_append] at h₁ h₂
      rcases h₁ with ht₁ | hts₁ <;> rcases h₂ with ht₂ | hts₂
      · exact eulerTourAux_parenthesis t clock ht₁ ht₂
      · have hb₁ := eulerTourAux_bounds t clock ht₁
        have hb₂ := eulerForestAux_bounds ts' (eulerTourAux t clock).2 hts₂
        exact Or.inl (by omega)
      · have hb₁ := eulerForestAux_bounds ts' (eulerTourAux t clock).2 hts₁
        have hb₂ := eulerTourAux_bounds t clock ht₂
        exact Or.inr (Or.inl (by omega))
      · exact eulerForestAux_parenthesis ts' (eulerTourAux t clock).2 hts₁ hts₂
end

/-! ### 5. Subtree-Interval Bijection and Subtree Size Theorem -/

/- Every subtree `s` of `t` appears as a contiguous clock slice `[c_s, c_s + s.size - 1]`
   in `eulerTourAux t clock`, with root entry `(s.root, c_s, c_s + s.size - 1)` and exact
   membership characterization. -/
mutual
  theorem subtree_interval_spec {α : Type} (t : Tree α) (clock : Nat)
      (hnd : t.nodes.Nodup) {s : Tree α} (hsub : SubtreeOf s t) :
      ∃ c_s : Nat,
        (s.root, c_s, c_s + s.size - 1) ∈ (eulerTourAux t clock).1 ∧
        ∀ {v a b}, (v, a, b) ∈ (eulerTourAux t clock).1 →
          (v ∈ s.nodes ↔ c_s ≤ a ∧ b ≤ c_s + s.size - 1) ∧
          (v ∈ s.nodes ↔ c_s ≤ a ∧ a ≤ c_s + s.size - 1) := by
    match t with
    | .node r cs =>
      cases hsub with
      | refl =>
        have hend := (eulerForestAux_keys_and_end cs (clock + 1)).2
        have hsz := Tree.size_node r cs
        refine ⟨clock, ?_, ?_⟩
        · simp only [eulerTourAux, Tree.root, List.mem_cons]
          left
          have heq : (eulerForestAux cs (clock + 1)).2 - 1 = clock + (Tree.node r cs).size - 1 := by
            omega
          rw [heq]
        · intro v a b hmem
          have hv := mem_nodes_of_mem_eulerTourAux hmem
          have hb := eulerTourAux_bounds (Tree.node r cs) clock hmem
          exact ⟨⟨fun _ => ⟨hb.1, by omega⟩, fun _ => hv⟩,
            ⟨fun _ => ⟨hb.1, by omega⟩, fun _ => hv⟩⟩
      | child hc hsub_c =>
        have hnd_cons := List.nodup_cons.mp hnd
        rcases forest_subtree_interval_spec cs (clock + 1) hnd_cons.2 hc hsub_c with
          ⟨c_s, hcs_mem, hcs_bounds, hcs_iff⟩
        refine ⟨c_s, ?_, ?_⟩
        · simp only [eulerTourAux, List.mem_cons]
          exact Or.inr hcs_mem
        · intro v a b hmem
          simp only [eulerTourAux, List.mem_cons] at hmem
          rcases hmem with heq | hmem_cs
          · cases heq
            have hr_not_s : r ∉ s.nodes := fun hrs =>
              hnd_cons.1 (mem_forestNodes_of_mem hc (hsub_c.nodes_subset r hrs))
            exact ⟨⟨fun hr => False.elim (hr_not_s hr), fun h => by omega⟩,
              ⟨fun hr => False.elim (hr_not_s hr), fun h => by omega⟩⟩
          · exact hcs_iff hmem_cs

  theorem forest_subtree_interval_spec {α : Type} (ts : List (Tree α)) (clock : Nat)
      (hnd : (forestNodes ts).Nodup) {c s : Tree α} (hc : c ∈ ts) (hsub : SubtreeOf s c) :
      ∃ c_s : Nat,
        (s.root, c_s, c_s + s.size - 1) ∈ (eulerForestAux ts clock).1 ∧
        (clock ≤ c_s ∧ c_s + s.size ≤ clock + forestSize ts) ∧
        ∀ {v a b}, (v, a, b) ∈ (eulerForestAux ts clock).1 →
          (v ∈ s.nodes ↔ c_s ≤ a ∧ b ≤ c_s + s.size - 1) ∧
          (v ∈ s.nodes ↔ c_s ≤ a ∧ a ≤ c_s + s.size - 1) := by
    match ts with
    | [] => cases hc
    | t :: ts' =>
      simp only [forestNodes] at hnd
      rcases nodup_append_disjoint hnd with ⟨hnd_t, hnd_ts', hdisj⟩
      have ht_end := (eulerTourAux_keys_and_end t clock).2
      have hfs := forestSize_cons t ts'
      rcases List.mem_cons.mp hc with hct | hts'
      · have hsub_t : SubtreeOf s t := hct ▸ hsub
        rcases subtree_interval_spec t clock hnd_t hsub_t with ⟨c_s, hmem_t, hiff_t⟩
        have hb_root := eulerTourAux_bounds t clock hmem_t
        have hpos_s := Tree.size_pos s
        refine ⟨c_s, ?_, ⟨by omega, by omega⟩, ?_⟩
        · simp only [eulerForestAux, List.mem_append]
          exact Or.inl hmem_t
        · intro v a b hmem
          simp only [eulerForestAux, List.mem_append] at hmem
          rcases hmem with hmem_t' | hmem_ts'
          · exact hiff_t hmem_t'
          · have hv_ts' := mem_forestNodes_of_mem_eulerForestAux hmem_ts'
            have hb_v := eulerForestAux_bounds ts' (eulerTourAux t clock).2 hmem_ts'
            have hv_not_s : v ∉ s.nodes := fun hvs =>
              hdisj v (hsub_t.nodes_subset v hvs) hv_ts'
            exact ⟨⟨fun hv => False.elim (hv_not_s hv), fun h => by omega⟩,
              ⟨fun hv => False.elim (hv_not_s hv), fun h => by omega⟩⟩
      · rcases forest_subtree_interval_spec ts' (eulerTourAux t clock).2 hnd_ts' hts' hsub with
          ⟨c_s, hmem_ts', hb_cs, hiff_ts'⟩
        refine ⟨c_s, ?_, ⟨by omega, by omega⟩, ?_⟩
        · simp only [eulerForestAux, List.mem_append]
          exact Or.inr hmem_ts'
        · intro v a b hmem
          simp only [eulerForestAux, List.mem_append] at hmem
          rcases hmem with hmem_t' | hmem_ts''
          · have hv_t := mem_nodes_of_mem_eulerTourAux hmem_t'
            have hb_v := eulerTourAux_bounds t clock hmem_t'
            have hv_not_s : v ∉ s.nodes := fun hvs =>
              hdisj v hv_t (mem_forestNodes_of_mem hts' (hsub.nodes_subset v hvs))
            exact ⟨⟨fun hv => False.elim (hv_not_s hv), fun h => by omega⟩,
              ⟨fun hv => False.elim (hv_not_s hv), fun h => by omega⟩⟩
          · exact hiff_ts' hmem_ts''
end

/-! ### 6. Main User-Facing Theorems on `tin` and `tout` -/

theorem lookup_eulerTour_spec {α : Type} [DecidableEq α] {t : Tree α}
    (hnd : t.nodes.Nodup) {u : α} (hu : u ∈ t.nodes) :
    (u, tin t u, tout t u) ∈ eulerTour t := by
  rcases mem_eulerTourAux_of_mem (clock := 0) hu with ⟨a, b, hmem⟩
  have hnd_keys : ((eulerTour t).map Prod.fst).Nodup := by
    unfold eulerTour
    rw [(eulerTourAux_keys_and_end t 0).1]
    exact hnd
  have hlook := lookupInterval_eq_of_mem hnd_keys hmem
  have htin : tin t u = a := by unfold tin; rw [hlook]
  have htout : tout t u = b := by unfold tout; rw [hlook]
  rw [htin, htout]
  exact hmem

/-- **Theorem 1 (Entry ≤ Exit):**
    For every node `u` in a unique-ID tree `t`, `tin t u ≤ tout t u`. -/
theorem tin_le_tout {α : Type} [DecidableEq α] {t : Tree α}
    (hnd : t.nodes.Nodup) {u : α} (hu : u ∈ t.nodes) :
    tin t u ≤ tout t u :=
  (eulerTourAux_bounds t 0 (lookup_eulerTour_spec hnd hu)).2.1

/-- **Theorem 2 (Interval Size Equals Subtree Size):**
    For every subtree `s` of a unique-ID tree `t` with root `u = s.root`,
    the closed Euler tour interval `[tin t u, tout t u]` has exact size `s.size`:
    `tout t u - tin t u + 1 = s.size`. -/
theorem interval_size_eq_subtree_size {α : Type} [DecidableEq α] {t s : Tree α}
    (hnd : t.nodes.Nodup) (hsub : SubtreeOf s t) :
    tout t s.root - tin t s.root + 1 = s.size := by
  rcases subtree_interval_spec t 0 hnd hsub with ⟨c_s, hmem, _⟩
  have hnd_keys : ((eulerTour t).map Prod.fst).Nodup := by
    unfold eulerTour
    rw [(eulerTourAux_keys_and_end t 0).1]
    exact hnd
  have hlook := lookupInterval_eq_of_mem hnd_keys hmem
  have htin : tin t s.root = c_s := by unfold tin; rw [hlook]
  have htout : tout t s.root = c_s + s.size - 1 := by unfold tout; rw [hlook]
  have hpos := Tree.size_pos s
  rw [htin, htout]
  omega

/-- **Theorem 3 (Parenthesis Nesting Property):**
    For any two nodes `u, v` in a unique-ID tree `t`, their intervals
    `[tin t u, tout t u]` and `[tin t v, tout t v]` are either strictly disjoint
    or nested one inside the other. -/
theorem euler_parenthesis_nesting {α : Type} [DecidableEq α] {t : Tree α}
    (hnd : t.nodes.Nodup) {u v : α} (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    tout t u < tin t v ∨ tout t v < tin t u ∨
    (tin t u ≤ tin t v ∧ tout t v ≤ tout t u) ∨
    (tin t v ≤ tin t u ∧ tout t u ≤ tout t v) :=
  eulerTourAux_parenthesis t 0 (lookup_eulerTour_spec hnd hu) (lookup_eulerTour_spec hnd hv)

theorem nodup_of_mem_forestNodes {α : Type} {cs : List (Tree α)}
    (hnd : (forestNodes cs).Nodup) {c : Tree α} (hc : c ∈ cs) : c.nodes.Nodup := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [forestNodes] at hnd
    rcases nodup_append_disjoint hnd with ⟨hnd_x, hnd_xs, _⟩
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact hnd_x
    · exact ih hnd_xs hxs

theorem eq_of_mem_forestNodes_nodup {α : Type} {cs : List (Tree α)}
    (hnd : (forestNodes cs).Nodup) {c₁ c₂ : Tree α} (hc₁ : c₁ ∈ cs) (hc₂ : c₂ ∈ cs)
    {x : α} (hx₁ : x ∈ c₁.nodes) (hx₂ : x ∈ c₂.nodes) : c₁ = c₂ := by
  induction cs with
  | nil => cases hc₁
  | cons y ys ih =>
    simp only [forestNodes] at hnd
    rcases nodup_append_disjoint hnd with ⟨_, hnd_ys, hdisj⟩
    rcases List.mem_cons.mp hc₁ with rfl | h₁' <;>
    rcases List.mem_cons.mp hc₂ with rfl | h₂'
    · rfl
    · exact False.elim (hdisj x hx₁ (mem_forestNodes_of_mem h₂' hx₂))
    · exact False.elim (hdisj x hx₂ (mem_forestNodes_of_mem h₁' hx₁))
    · exact ih hnd_ys h₁' h₂'

/-- Every node `u ∈ t.nodes` is the root of some subtree `s` of `t`. -/
theorem exists_subtree_root {α : Type} (t : Tree α) {u : α} (hu : u ∈ t.nodes) :
    ∃ s : Tree α, SubtreeOf s t ∧ s.root = u := by
  match t with
  | .node r cs =>
    simp only [Tree.nodes, List.mem_cons] at hu
    rcases hu with rfl | hcs
    · exact ⟨.node u cs, SubtreeOf.refl _, rfl⟩
    · rcases exists_mem_of_mem_forestNodes hcs with ⟨c, hc, huc⟩
      rcases exists_subtree_root c huc with ⟨s, hsc, hsroot⟩
      exact ⟨s, SubtreeOf.child hc hsc, hsroot⟩

/-- In a unique-ID tree `t`, the subtree rooted at `u` is unique. -/
theorem subtree_unique_of_nodup {α : Type} {t s₁ s₂ : Tree α}
    (hnd : t.nodes.Nodup) (h₁ : SubtreeOf s₁ t) (h₂ : SubtreeOf s₂ t)
    (hroot : s₁.root = s₂.root) : s₁ = s₂ := by
  match t with
  | .node r cs =>
    cases h₁ with
    | refl =>
      cases h₂ with
      | refl => rfl
      | child hc₂ hsub₂ =>
        exfalso
        have hnd_cons := List.nodup_cons.mp hnd
        have hr_in_s₂ : r ∈ s₂.nodes := by
          have : r = s₂.root := hroot
          rw [this]
          exact Tree.root_mem_nodes s₂
        exact hnd_cons.1 (mem_forestNodes_of_mem hc₂ (hsub₂.nodes_subset r hr_in_s₂))
    | child hc₁ hsub₁ =>
      cases h₂ with
      | refl =>
        exfalso
        have hnd_cons := List.nodup_cons.mp hnd
        have hr_in_s₁ : r ∈ s₁.nodes := by
          have : r = s₁.root := hroot.symm
          rw [this]
          exact Tree.root_mem_nodes s₁
        exact hnd_cons.1 (mem_forestNodes_of_mem hc₁ (hsub₁.nodes_subset r hr_in_s₁))
      | child hc₂ hsub₂ =>
        rename_i c₁ c₂
        have hnd_cs := (List.nodup_cons.mp hnd).2
        have hu_c₁ : s₁.root ∈ c₁.nodes := hsub₁.nodes_subset _ (Tree.root_mem_nodes s₁)
        have hu_c₂ : s₁.root ∈ c₂.nodes := hroot ▸ hsub₂.nodes_subset _ (Tree.root_mem_nodes s₂)
        have hc_eq : c₁ = c₂ := eq_of_mem_forestNodes_nodup hnd_cs hc₁ hc₂ hu_c₁ hu_c₂
        subst hc_eq
        exact subtree_unique_of_nodup (nodup_of_mem_forestNodes hnd_cs hc₁) hsub₁ hsub₂ hroot

/-- **Theorem 4 (Subtree-Interval Bijection):**
    For any two nodes `u, v` in a unique-ID tree `t`, `v` is in the subtree of `u`
    if and only if `tin t u ≤ tin t v ∧ tout t v ≤ tout t u`. -/
theorem inSubtree_iff_interval {α : Type} [DecidableEq α] {t : Tree α}
    (hnd : t.nodes.Nodup) {u v : α} (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    InSubtree t u v ↔ tin t u ≤ tin t v ∧ tout t v ≤ tout t u := by
  rcases exists_subtree_root t hu with ⟨s, hsub, hsroot⟩
  rcases subtree_interval_spec t 0 hnd hsub with ⟨c_s, hmem_s, hiff_s⟩
  have hnd_keys : ((eulerTour t).map Prod.fst).Nodup := by
    unfold eulerTour
    rw [(eulerTourAux_keys_and_end t 0).1]
    exact hnd
  have hlook_u : lookupInterval (eulerTour t) u = (c_s, c_s + s.size - 1) := by
    rw [← hsroot]
    exact lookupInterval_eq_of_mem hnd_keys hmem_s
  have htin_u : tin t u = c_s := by unfold tin; rw [hlook_u]
  have htout_u : tout t u = c_s + s.size - 1 := by unfold tout; rw [hlook_u]
  have hmem_v := lookup_eulerTour_spec hnd hv
  have hv_iff := (hiff_s hmem_v).1
  rw [htin_u, htout_u]
  constructor
  · rintro ⟨s', hsub', hs'root, hvs'⟩
    have heq : s' = s := subtree_unique_of_nodup hnd hsub' hsub (hs'root.trans hsroot.symm)
    subst heq
    exact hv_iff.mp hvs'
  · intro hbounds
    exact ⟨s, hsub, hsroot, hv_iff.mpr hbounds⟩

/-- **Corollary (Entry-Time Contiguous Range Characterization):**
    `v` is in the subtree of `u` if and only if `tin t u ≤ tin t v ∧ tin t v ≤ tout t u`. -/
theorem inSubtree_iff_tin_in_range {α : Type} [DecidableEq α] {t : Tree α}
    (hnd : t.nodes.Nodup) {u v : α} (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    InSubtree t u v ↔ tin t u ≤ tin t v ∧ tin t v ≤ tout t u := by
  rcases exists_subtree_root t hu with ⟨s, hsub, hsroot⟩
  rcases subtree_interval_spec t 0 hnd hsub with ⟨c_s, hmem_s, hiff_s⟩
  have hnd_keys : ((eulerTour t).map Prod.fst).Nodup := by
    unfold eulerTour
    rw [(eulerTourAux_keys_and_end t 0).1]
    exact hnd
  have hlook_u : lookupInterval (eulerTour t) u = (c_s, c_s + s.size - 1) := by
    rw [← hsroot]
    exact lookupInterval_eq_of_mem hnd_keys hmem_s
  have htin_u : tin t u = c_s := by unfold tin; rw [hlook_u]
  have htout_u : tout t u = c_s + s.size - 1 := by unfold tout; rw [hlook_u]
  have hmem_v := lookup_eulerTour_spec hnd hv
  have hv_iff := (hiff_s hmem_v).2
  rw [htin_u, htout_u]
  constructor
  · rintro ⟨s', hsub', hs'root, hvs'⟩
    have heq : s' = s := subtree_unique_of_nodup hnd hsub' hsub (hs'root.trans hsroot.symm)
    subst heq
    exact hv_iff.mp hvs'
  · intro hbounds
    exact ⟨s, hsub, hsroot, hv_iff.mpr hbounds⟩

end Algorithms.EulerTourSubtreeFlattening

#print axioms Algorithms.EulerTourSubtreeFlattening.tin_le_tout
#print axioms Algorithms.EulerTourSubtreeFlattening.interval_size_eq_subtree_size
#print axioms Algorithms.EulerTourSubtreeFlattening.euler_parenthesis_nesting
#print axioms Algorithms.EulerTourSubtreeFlattening.inSubtree_iff_interval
#print axioms Algorithms.EulerTourSubtreeFlattening.inSubtree_iff_tin_in_range
