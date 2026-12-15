/-
  Theorem 71: Metric TSP 2-Approximation via MST Doubling & Shortcutting
  (Rosenkrantz, Stearns, Lewis, 1977)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.MetricTSP

/-- A finite metric space on `Fin n` with `Nat`-valued distances. -/
structure MetricSpace (n : Nat) where
  dist : Fin n → Fin n → Nat
  dist_self : ∀ u, dist u u = 0
  dist_symm : ∀ u v, dist u v = dist v u
  dist_tri : ∀ u v w, dist u w ≤ dist u v + dist v w

/-- Weight of a walk (sum of consecutive edge distances). -/
def walkWeight {n : Nat} (M : MetricSpace n) : List (Fin n) → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => M.dist u v + walkWeight M (v :: rest)

/-- Weight of a closed tour (walk plus the closing edge from last back to first). -/
def tourWeight {n : Nat} (M : MetricSpace n) : List (Fin n) → Nat
  | [] => 0
  | u :: rest => walkWeight M ((u :: rest) ++ [u])

/-- A list of vertices is a Hamiltonian tour if it visits every vertex in `Fin n`
    without duplicates and is non-empty. -/
def IsHamiltonianTour {n : Nat} (t : List (Fin n)) : Prop :=
  t ≠ [] ∧ t.Nodup ∧ ∀ v : Fin n, v ∈ t

/-- A rooted tree over `Fin n`. -/
inductive RTree (n : Nat) where
  | node : Fin n → List (RTree n) → RTree n

/-- Root vertex of a rooted tree. -/
def RTree.root {n : Nat} : RTree n → Fin n
  | .node r _ => r

/-- Preorder list of vertices in a rooted tree. -/
def treeVertices {n : Nat} : RTree n → List (Fin n)
  | .node r cs => r :: treeListVertices cs
where
  treeListVertices : List (RTree n) → List (Fin n)
    | [] => []
    | c :: cs => treeVertices c ++ treeListVertices cs

/-- Total edge weight of a rooted tree. -/
def treeWeight {n : Nat} (M : MetricSpace n) : RTree n → Nat
  | .node r cs => treeListWeight M r cs
where
  treeListWeight (M : MetricSpace n) (parent : Fin n) : List (RTree n) → Nat
    | [] => 0
    | c :: cs => M.dist parent c.root + treeWeight M c + treeListWeight M parent cs

/-- A rooted tree is a spanning tree of `Fin n` if its vertices have no duplicates
    and cover all of `Fin n`. -/
def IsSpanningTree {n : Nat} (T : RTree n) : Prop :=
  (treeVertices T).Nodup ∧ ∀ v : Fin n, v ∈ treeVertices T

/-- A spanning tree `T` is a Minimum Spanning Tree (MST) if no spanning tree has
    strictly smaller weight. -/
def IsMST {n : Nat} (M : MetricSpace n) (T : RTree n) : Prop :=
  IsSpanningTree T ∧ ∀ T' : RTree n, IsSpanningTree T' → treeWeight M T ≤ treeWeight M T'

/-- Eulerian DFS traversal of a rooted tree: starts at `T.root`, traverses each
    child subtree and returns to `T.root`. -/
def eulerTour {n : Nat} : RTree n → List (Fin n)
  | .node r cs => r :: eulerChildren r cs
where
  eulerChildren (r : Fin n) : List (RTree n) → List (Fin n)
    | [] => []
    | c :: cs => eulerTour c ++ r :: eulerChildren r cs

/-- Deduplicate a walk by keeping only the first occurrence of each vertex. -/
def shortcutAux {n : Nat} (seen : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: rest =>
    if v ∈ seen then shortcutAux seen rest
    else v :: shortcutAux (v :: seen) rest

/-- Shortcutting a walk removes repeated vertices while preserving first-visit order. -/
def shortcut {n : Nat} (w : List (Fin n)) : List (Fin n) :=
  shortcutAux [] w

/-- The 2-approximation Metric TSP algorithm: take the Eulerian DFS walk of an MST
    and shortcut repeated vertices. -/
def tspApprox {n : Nat} (T : RTree n) : List (Fin n) :=
  shortcut (eulerTour T)

/-! ### Part 1: Walk Weight Utilities & MST Lower Bound -/

theorem walkWeight_append_singleton {n : Nat} (M : MetricSpace n) :
    ∀ (u : Fin n) (rest : List (Fin n)) (w : Fin n),
      walkWeight M ((u :: rest) ++ [w]) =
        walkWeight M (u :: rest) + M.dist ((u :: rest).getLast (by simp)) w
  | u, [], w => by
    simp [walkWeight]
  | u, v :: rest, w => by
    have ih := walkWeight_append_singleton M v rest w
    simp only [List.cons_append, walkWeight] at ih ⊢
    have hlast : (u :: v :: rest).getLast (by simp) = (v :: rest).getLast (by simp) := rfl
    rw [hlast, ih, Nat.add_assoc]

theorem walkWeight_append {n : Nat} (M : MetricSpace n) :
    ∀ (l₁ : List (Fin n)) (h₁ : l₁ ≠ []) (v : Fin n) (l₂ : List (Fin n)),
      walkWeight M (l₁ ++ v :: l₂) =
        walkWeight M l₁ + M.dist (l₁.getLast h₁) v + walkWeight M (v :: l₂)
  | [], h₁, _, _ => absurd rfl h₁
  | [u], _, v, l₂ => by
    simp [walkWeight]
  | u :: x :: rest, _, v, l₂ => by
    have ih := walkWeight_append M (x :: rest) (by simp) v l₂
    simp only [List.cons_append, walkWeight] at ih ⊢
    have hlast : (u :: x :: rest).getLast (by simp) = (x :: rest).getLast (by simp) := rfl
    rw [hlast, ih]
    omega

/-- Deleting the closing edge of a Hamiltonian tour yields a spanning path tree. -/
def pathToTree {n : Nat} : (l : List (Fin n)) → l ≠ [] → RTree n
  | [], h => absurd rfl h
  | [u], _ => .node u []
  | u :: v :: rest, _ => .node u [pathToTree (v :: rest) (by simp)]

theorem pathToTree_root {n : Nat} :
    ∀ (l : List (Fin n)) (h : l ≠ []),
      (pathToTree l h).root = l.head h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

theorem pathToTree_vertices {n : Nat} :
    ∀ (l : List (Fin n)) (h : l ≠ []),
      treeVertices (pathToTree l h) = l
  | [], h => absurd rfl h
  | [u], _ => by simp [pathToTree, treeVertices, treeVertices.treeListVertices]
  | u :: v :: rest, _ => by
    simp [pathToTree, treeVertices, treeVertices.treeListVertices,
      pathToTree_vertices (v :: rest) (by simp)]

theorem pathToTree_weight {n : Nat} (M : MetricSpace n) :
    ∀ (l : List (Fin n)) (h : l ≠ []),
      treeWeight M (pathToTree l h) = walkWeight M l
  | [], h => absurd rfl h
  | [u], _ => by simp [pathToTree, treeWeight, treeWeight.treeListWeight, walkWeight]
  | u :: v :: rest, _ => by
    have ih := pathToTree_weight M (v :: rest) (by simp)
    have hr := pathToTree_root (v :: rest) (by simp)
    simp [pathToTree, treeWeight, treeWeight.treeListWeight, walkWeight, ih, hr]

/-- (1) MST Lower Bound: deleting one edge of any Hamiltonian tour yields a spanning
    tree of weight at most `tourWeight`, hence any MST has weight `≤ tourWeight`. -/
theorem mst_lower_bound {n : Nat} (M : MetricSpace n) (T : RTree n) (hMST : IsMST M T)
    (optTour : List (Fin n)) (hTour : IsHamiltonianTour optTour) :
    treeWeight M T ≤ tourWeight M optTour := by
  rcases hTour with ⟨hne, hnodup, hcov⟩
  let P := pathToTree optTour hne
  have hSpan : IsSpanningTree P := by
    refine ⟨?_, ?_⟩
    · rw [pathToTree_vertices optTour hne]; exact hnodup
    · intro v; rw [pathToTree_vertices optTour hne]; exact hcov v
  have hle1 : treeWeight M T ≤ treeWeight M P := hMST.2 P hSpan
  have hle2 : treeWeight M P = walkWeight M optTour := pathToTree_weight M optTour hne
  cases optTour with
  | nil => exact absurd rfl hne
  | cons u rest =>
    have htw : tourWeight M (u :: rest) =
        walkWeight M (u :: rest) + M.dist ((u :: rest).getLast (by simp)) u :=
      walkWeight_append_singleton M u rest u
    omega

/-! ### Part 2: Eulerian DFS Walk & Tree Doubling Bound -/

theorem eulerTour_ne_nil {n : Nat} (T : RTree n) : eulerTour T ≠ [] := by
  cases T with
  | node r cs => simp [eulerTour]

theorem eulerTour_head {n : Nat} (T : RTree n) :
    (eulerTour T).head (eulerTour_ne_nil T) = T.root := by
  cases T with
  | node r cs => rfl

theorem eulerTour_last {n : Nat} (T : RTree n) :
    (eulerTour T).getLast (eulerTour_ne_nil T) = T.root := by
  cases T with
  | node r cs =>
    simp only [eulerTour, RTree.root]
    induction cs with
    | nil => simp [eulerTour.eulerChildren]
    | cons c cs ih =>
      simp only [eulerTour.eulerChildren]
      have hne : eulerTour c ++ r :: eulerTour.eulerChildren r cs ≠ [] := by
        simp [eulerTour_ne_nil c]
      rw [List.getLast_cons hne]
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      exact ih

theorem eulerTour_mem_iff {n : Nat} (T : RTree n) (v : Fin n) :
    v ∈ eulerTour T ↔ v ∈ treeVertices T := by
  match T with
  | .node r cs =>
    simp only [eulerTour, treeVertices, List.mem_cons]
    have hcs : ∀ (l : List (RTree n)),
        (∀ c ∈ l, v ∈ eulerTour c ↔ v ∈ treeVertices c) →
        ((v ∈ eulerTour.eulerChildren r l) ↔
          (v ∈ treeVertices.treeListVertices l ∨ (l ≠ [] ∧ v = r))) := by
      intro l hih
      induction l with
      | nil => simp [eulerTour.eulerChildren, treeVertices.treeListVertices]
      | cons c rest ih =>
        have ihc := hih c (List.mem_cons_self ..)
        have ih_rest := ih (fun x hx => hih x (List.mem_cons_of_mem c hx))
        simp only [eulerTour.eulerChildren, treeVertices.treeListVertices,
          List.mem_append, List.mem_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [ihc, ih_rest]
        constructor
        · intro h
          rcases h with h1 | rfl | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr rfl
          · rcases h2 with h2a | ⟨_, rfl⟩
            · exact Or.inl (Or.inr h2a)
            · exact Or.inr rfl
        · intro h
          rcases h with (h1 | h2) | rfl
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inl rfl)
    rw [hcs cs (fun c hc =>
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have h1 := List.sizeOf_lt_of_mem hc
        simp only [RTree.node.sizeOf_spec]
        omega
      eulerTour_mem_iff c v)]
    constructor
    · intro h
      rcases h with rfl | h1 | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr h1
      · exact Or.inl rfl
    · intro h
      rcases h with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
termination_by sizeOf T

/-- (2) Tree Doubling Bound: the Eulerian DFS walk of any rooted tree `T` has
    weight exactly `2 * treeWeight M T`. -/
theorem eulerTour_weight {n : Nat} (M : MetricSpace n) (T : RTree n) :
    walkWeight M (eulerTour T) = 2 * treeWeight M T := by
  match T with
  | .node r cs =>
    simp only [eulerTour, treeWeight]
    have hcs : ∀ (l : List (RTree n)),
        (∀ c ∈ l, walkWeight M (eulerTour c) = 2 * treeWeight M c) →
        walkWeight M (r :: eulerTour.eulerChildren r l) =
          2 * treeWeight.treeListWeight M r l := by
      intro l hih
      induction l with
      | nil => simp [eulerTour.eulerChildren, treeWeight.treeListWeight, walkWeight]
      | cons c rest ih =>
        have hih_c := hih c (List.mem_cons_self ..)
        have hih_rest := ih (fun x hx => hih x (List.mem_cons_of_mem c hx))
        simp only [eulerTour.eulerChildren, treeWeight.treeListWeight]
        have hec : eulerTour c ≠ [] := eulerTour_ne_nil c
        have hhead : (eulerTour c).head hec = c.root := eulerTour_head c
        have hlast : (eulerTour c).getLast hec = c.root := eulerTour_last c
        -- Expand `r :: (eulerTour c ++ r :: eulerChildren r rest)`
        have hcons_app :
            r :: (eulerTour c ++ r :: eulerTour.eulerChildren r rest) =
              (r :: eulerTour c) ++ r :: eulerTour.eulerChildren r rest := rfl
        rw [hcons_app]
        have hrne : r :: eulerTour c ≠ [] := by simp
        rw [walkWeight_append M (r :: eulerTour c) hrne r (eulerTour.eulerChildren r rest)]
        have hlast_r : (r :: eulerTour c).getLast hrne = c.root := by
          rw [List.getLast_cons hec, hlast]
        rw [hlast_r]
        have hstep1 : walkWeight M (r :: eulerTour c) = M.dist r c.root + walkWeight M (eulerTour c) := by
          cases hce : eulerTour c with
          | nil => exact absurd hce hec
          | cons hd tl =>
            have hhd : hd = c.root := by
              rw [← hhead]; simp [hce]
            rw [hhd]; rfl
        rw [hstep1, hih_c, hih_rest, M.dist_symm c.root r]
        omega
    exact hcs cs (fun c hc =>
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have h1 := List.sizeOf_lt_of_mem hc
        simp only [RTree.node.sizeOf_spec]
        omega
      eulerTour_weight M c)
termination_by sizeOf T

/-! ### Part 3: Triangle-Inequality Shortcutting -/

/-- Skipping one intermediate vertex in a walk cannot increase its weight. -/
theorem walkWeight_skip {n : Nat} (M : MetricSpace n) (u a : Fin n) :
    ∀ (l : List (Fin n)), walkWeight M (u :: l) ≤ walkWeight M (u :: a :: l)
  | [] => by simp [walkWeight]
  | v :: vs => by
    simp only [walkWeight]
    have htri := M.dist_tri u a v
    omega

/-- Any subsequence of a walk with the same starting vertex has weight at most the
    original walk's weight. -/
theorem walkWeight_cons_sublist_le {n : Nat} (M : MetricSpace n) {s w : List (Fin n)}
    (h : List.Sublist s w) : ∀ (u : Fin n), walkWeight M (u :: s) ≤ walkWeight M (u :: w) := by
  induction h with
  | slnil => intro u; exact Nat.le_refl _
  | cons a _ ih =>
    intro u
    exact Nat.le_trans (ih u) (walkWeight_skip M u a _)
  | cons_cons a _ ih =>
    intro u
    simp only [walkWeight]
    exact Nat.add_le_add_left (ih a) (M.dist u a)

/-- Any subsequence of a walk has weight at most the original walk's weight. -/
theorem walkWeight_sublist_le {n : Nat} (M : MetricSpace n) {s w : List (Fin n)}
    (h : List.Sublist s w) : walkWeight M s ≤ walkWeight M w := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a hsub ih =>
    cases hsub with
    | slnil => simp [walkWeight]
    | _ =>
      have hge : ∀ (x : Fin n) (l : List (Fin n)), walkWeight M l ≤ walkWeight M (x :: l) := by
        intro x l
        cases l with
        | nil => simp [walkWeight]
        | cons y ys => simp [walkWeight]
      exact Nat.le_trans ih (hge a _)
  | cons_cons a hsub _ =>
    exact walkWeight_cons_sublist_le M hsub a

theorem shortcutAux_sublist {n : Nat} :
    ∀ (seen w : List (Fin n)), List.Sublist (shortcutAux seen w) w
  | _, [] => List.Sublist.slnil
  | seen, v :: rest => by
    simp only [shortcutAux]
    split
    · exact List.Sublist.cons v (shortcutAux_sublist seen rest)
    · exact List.Sublist.cons_cons v (shortcutAux_sublist (v :: seen) rest)

theorem shortcutAux_mem_iff {n : Nat} :
    ∀ (seen w : List (Fin n)) (x : Fin n),
      x ∈ shortcutAux seen w ↔ (x ∈ w ∧ x ∉ seen)
  | _, [], _ => by simp [shortcutAux]
  | seen, v :: rest, x => by
    simp only [shortcutAux]
    split
    · rename_i hseen
      rw [shortcutAux_mem_iff seen rest x]
      constructor
      · rintro ⟨hx, hns⟩; exact ⟨List.mem_cons_of_mem v hx, hns⟩
      · rintro ⟨hx, hns⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd hseen hns
        · exact ⟨hrest, hns⟩
    · rename_i hnseen
      simp only [List.mem_cons]
      rw [shortcutAux_mem_iff (v :: seen) rest x]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨hx, _, hns⟩)
        · exact ⟨Or.inl rfl, hnseen⟩
        · exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hrest, hns⟩
        · exact Or.inl rfl
        · by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hrest, hxv, hns⟩

theorem shortcutAux_nodup {n : Nat} :
    ∀ (seen w : List (Fin n)), (shortcutAux seen w).Nodup
  | _, [] => by simp [shortcutAux]
  | seen, v :: rest => by
    simp only [shortcutAux]
    split
    · exact shortcutAux_nodup seen rest
    · rw [List.nodup_cons]
      refine ⟨?_, shortcutAux_nodup (v :: seen) rest⟩
      intro hv
      have := (shortcutAux_mem_iff (v :: seen) rest v).mp hv
      exact this.2 (List.mem_cons_self ..)

theorem shortcut_sublist {n : Nat} (w : List (Fin n)) : List.Sublist (shortcut w) w :=
  shortcutAux_sublist [] w

theorem shortcut_nodup {n : Nat} (w : List (Fin n)) : (shortcut w).Nodup :=
  shortcutAux_nodup [] w

theorem shortcut_mem_iff {n : Nat} (w : List (Fin n)) (x : Fin n) :
    x ∈ shortcut w ↔ x ∈ w := by
  simp [shortcut, shortcutAux_mem_iff]

theorem shortcut_cons {n : Nat} (u : Fin n) (rest : List (Fin n)) :
    shortcut (u :: rest) = u :: shortcutAux [u] rest := by
  simp [shortcut, shortcutAux]

/-- (3) Triangle-Inequality Shortcutting: for any closed walk `w` (starting and ending
    at the same vertex `r`), `tourWeight M (shortcut w) ≤ walkWeight M w`. -/
theorem shortcut_tourWeight_le {n : Nat} (M : MetricSpace n) (w : List (Fin n))
    (hne : w ≠ []) (hclosed : w.getLast hne = w.head hne) :
    tourWeight M (shortcut w) ≤ walkWeight M w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons r rest =>
    have hsc : shortcut (r :: rest) = r :: shortcutAux [r] rest := shortcut_cons r rest
    rw [hsc]
    simp only [tourWeight]
    have hsub1 : List.Sublist (r :: shortcutAux [r] rest) (r :: rest) := by
      rw [← hsc]; exact shortcut_sublist (r :: rest)
    have hsub2 : List.Sublist ((r :: shortcutAux [r] rest) ++ [r]) ((r :: rest) ++ [r]) :=
      List.Sublist.append hsub1 (List.Sublist.refl [r])
    have hle := walkWeight_sublist_le M hsub2
    have happ := walkWeight_append_singleton M r rest r
    have hlast : (r :: rest).getLast (by simp) = r := hclosed
    rw [happ, hlast, M.dist_self r, Nat.add_zero] at hle
    exact hle

/-! ### Part 4: Main 2-Approximation Theorem -/

/-- The output of `tspApprox T` for any spanning tree `T` is a valid Hamiltonian tour. -/
theorem tspApprox_hamiltonian {n : Nat} (T : RTree n) (hSpan : IsSpanningTree T) :
    IsHamiltonianTour (tspApprox T) := by
  refine ⟨?_, shortcut_nodup (eulerTour T), ?_⟩
  · cases T with
    | node r cs =>
      simp [tspApprox, eulerTour, shortcut_cons]
  · intro v
    rw [tspApprox, shortcut_mem_iff, eulerTour_mem_iff]
    exact hSpan.2 v

/-- (4) Metric TSP 2-Approximation Theorem (Rosenkrantz–Stearns–Lewis 1977):
    For any MST `T` and any Hamiltonian tour `optTour`, the shortcut Eulerian DFS tour
    `tspApprox T` is a valid Hamiltonian tour with weight at most `2 * tourWeight M optTour`. -/
theorem metric_tsp_2_approx {n : Nat} (M : MetricSpace n) (T : RTree n) (hMST : IsMST M T)
    (optTour : List (Fin n)) (hTour : IsHamiltonianTour optTour) :
    IsHamiltonianTour (tspApprox T) ∧
      tourWeight M (tspApprox T) ≤ 2 * tourWeight M optTour := by
  refine ⟨tspApprox_hamiltonian T hMST.1, ?_⟩
  have h1 : tourWeight M (tspApprox T) ≤ walkWeight M (eulerTour T) := by
    apply shortcut_tourWeight_le M (eulerTour T) (eulerTour_ne_nil T)
    rw [eulerTour_last T, eulerTour_head T]
  have h2 : walkWeight M (eulerTour T) = 2 * treeWeight M T :=
    eulerTour_weight M T
  have h3 : treeWeight M T ≤ tourWeight M optTour :=
    mst_lower_bound M T hMST optTour hTour
  omega

end Algorithms.MetricTSP

#print axioms Algorithms.MetricTSP.mst_lower_bound
#print axioms Algorithms.MetricTSP.eulerTour_weight
#print axioms Algorithms.MetricTSP.shortcut_tourWeight_le
#print axioms Algorithms.MetricTSP.tspApprox_hamiltonian
#print axioms Algorithms.MetricTSP.metric_tsp_2_approx
