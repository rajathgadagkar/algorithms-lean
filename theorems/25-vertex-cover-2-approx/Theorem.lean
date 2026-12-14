/-
  Theorem 25: 2-Approximation for Minimum Vertex Cover via Maximal Matching
  (Gavril 1974, Yannakakis)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.VertexCoverApprox

/-- A finite undirected simple graph on vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- The flat list of endpoints of a list of edges. -/
def endpoints {n : Nat} : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (u, v) :: rest => u :: v :: endpoints rest

/-- A list of vertices `C` is a vertex cover of `G` if every edge has at least one endpoint in `C`. -/
def IsVertexCover {n : Nat} (G : SimpleGraph n) (C : List (Fin n)) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → u ∈ C ∨ v ∈ C

/-- A list of edges `M` is a matching in `G` if every edge is present in `G` and
    all endpoints of edges in `M` are pairwise distinct. -/
def IsMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2 = true) ∧ (endpoints M).Nodup

/-- A matching `M` is maximal if no edge `(u, v)` of `G` can be added to `M` while
    preserving the matching property. -/
def IsMaximalMatching {n : Nat} (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsMatching G M ∧ ∀ u v : Fin n, G.adj u v = true → ¬ IsMatching G ((u, v) :: M)

/-! ### Basic Lemmas on Endpoints -/

theorem endpoints_length {n : Nat} (M : List (Fin n × Fin n)) :
    (endpoints M).length = 2 * M.length := by
  induction M with
  | nil => simp [endpoints]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp [endpoints, ih]
    omega

theorem mem_endpoints_of_mem {n : Nat} {M : List (Fin n × Fin n)} {e : Fin n × Fin n}
    (he : e ∈ M) : e.1 ∈ endpoints M ∧ e.2 ∈ endpoints M := by
  induction M with
  | nil => cases he
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    · simp [endpoints]
    · have ⟨h1, h2⟩ := ih htl
      simp [endpoints, h1, h2]

/-! ### Part 1: Matching Lower Bound (`|M| ≤ |C|`) -/

/-- Helper: erasing an element from a list preserves membership of all distinct elements. -/
private theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α]
    {x y : α} {l : List α} (hne : x ≠ y) (hx : x ∈ l) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.erase_cons]
    by_cases hdy : (hd == y) = true
    · have hEq : hd = y := eq_of_beq hdy
      subst hEq
      simp only [hdy, ↓reduceIte]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact absurd rfl hne
      · exact htl
    · simp only [hdy, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (ih htl)

/-- Helper: erasing a member decreases list length by 1. -/
private theorem length_erase_add_one {α : Type} [BEq α] [LawfulBEq α]
    {x : α} {l : List α} (hx : x ∈ l) : (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.erase_cons]
    by_cases hdx : (hd == x) = true
    · simp [hdx]
    · simp only [hdx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · simp at hdx
      · have := ih htl
        omega

/-- Core combinatorial lower bound: any hitting set `C` for a list of vertex-disjoint
    edges `M` has size at least `|M|`. -/
theorem matching_le_hitting_set {n : Nat} (M : List (Fin n × Fin n)) (C : List (Fin n))
    (hnd : (endpoints M).Nodup) (hcov : ∀ e ∈ M, e.1 ∈ C ∨ e.2 ∈ C) :
    M.length ≤ C.length := by
  induction M generalizing C with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨huv, hu_rest⟩, hv_rest, hnd_rest⟩
    have hcov_hd : u ∈ C ∨ v ∈ C := hcov (u, v) (List.mem_cons_self ..)
    rcases hcov_hd with huC | hvC
    · have hlen : (C.erase u).length + 1 = C.length := length_erase_add_one huC
      have hcov_rest : ∀ e' ∈ rest, e'.1 ∈ C.erase u ∨ e'.2 ∈ C.erase u := by
        intro e' he'
        have ⟨h1, h2⟩ := mem_endpoints_of_mem he'
        have hne1 : e'.1 ≠ u := fun h => hu_rest (h ▸ h1)
        have hne2 : e'.2 ≠ u := fun h => hu_rest (h ▸ h2)
        rcases hcov e' (List.mem_cons_of_mem _ he') with hc1 | hc2
        · exact Or.inl (mem_erase_of_ne hne1 hc1)
        · exact Or.inr (mem_erase_of_ne hne2 hc2)
      have hih := ih (C.erase u) hnd_rest hcov_rest
      simp only [List.length_cons]
      omega
    · have hlen : (C.erase v).length + 1 = C.length := length_erase_add_one hvC
      have hcov_rest : ∀ e' ∈ rest, e'.1 ∈ C.erase v ∨ e'.2 ∈ C.erase v := by
        intro e' he'
        have ⟨h1, h2⟩ := mem_endpoints_of_mem he'
        have hne1 : e'.1 ≠ v := fun h => hv_rest (h ▸ h1)
        have hne2 : e'.2 ≠ v := fun h => hv_rest (h ▸ h2)
        rcases hcov e' (List.mem_cons_of_mem _ he') with hc1 | hc2
        · exact Or.inl (mem_erase_of_ne hne1 hc1)
        · exact Or.inr (mem_erase_of_ne hne2 hc2)
      have hih := ih (C.erase v) hnd_rest hcov_rest
      simp only [List.length_cons]
      omega

/-- **Theorem 1 (Matching Lower Bound):** For any matching `M` and any vertex cover `C`,
    `|M| ≤ |C|`. -/
theorem matching_le_vertex_cover {n : Nat} (G : SimpleGraph n)
    (M : List (Fin n × Fin n)) (C : List (Fin n))
    (hM : IsMatching G M) (hC : IsVertexCover G C) :
    M.length ≤ C.length :=
  matching_le_hitting_set M C hM.2 (fun e he => hC e.1 e.2 (hM.1 e he))

/-! ### Part 2: Feasibility of Maximal Matching Endpoints -/

/-- **Theorem 2 (Feasibility):** If `M` is a maximal matching in `G`, then the set
    `V(M) = endpoints M` of all endpoints of edges in `M` is a valid vertex cover of `G`. -/
theorem maximal_matching_endpoints_is_vertex_cover {n : Nat} (G : SimpleGraph n)
    (M : List (Fin n × Fin n)) (hMax : IsMaximalMatching G M) :
    IsVertexCover G (endpoints M) := by
  intro u v hadj
  by_cases hu : u ∈ endpoints M
  · exact Or.inl hu
  · by_cases hv : v ∈ endpoints M
    · exact Or.inr hv
    · exfalso
      have hne : u ≠ v := by
        intro heq
        subst heq
        rw [G.loopless] at hadj
        cases hadj
      have hMatch' : IsMatching G ((u, v) :: M) := by
        constructor
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | htl
          · exact hadj
          · exact hMax.1.1 e htl
        · simp only [endpoints, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hne, hu⟩, hv, hMax.1.2⟩
      exact hMax.2 u v hadj hMatch'

/-! ### Part 3: 2-Approximation Guarantee -/

/-- **Theorem 3 (2-Approximation Guarantee):** For any maximal matching `M` and any
    vertex cover `C*` of `G`, the vertex cover `V(M) = endpoints M` satisfies
    `|V(M)| = 2 * |M| ≤ 2 * |C*|`. -/
theorem maximal_matching_two_approx {n : Nat} (G : SimpleGraph n)
    (M : List (Fin n × Fin n)) (C : List (Fin n))
    (hMax : IsMaximalMatching G M) (hC : IsVertexCover G C) :
    IsVertexCover G (endpoints M) ∧
    (endpoints M).Nodup ∧
    (endpoints M).length = 2 * M.length ∧
    (endpoints M).length ≤ 2 * C.length := by
  have hvc := maximal_matching_endpoints_is_vertex_cover G M hMax
  have hlen := endpoints_length M
  have hlb := matching_le_vertex_cover G M C hMax.1 hC
  exact ⟨hvc, hMax.1.2, hlen, by omega⟩

/-! ### Part 4: Constructive Greedy Maximal-Matching 2-Approximation Algorithm -/

/-- All ordered pairs of vertices in `Fin n`. -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

/-- Greedy loop scanning candidate edges and adding any edge whose endpoints are unmatched. -/
def greedyLoop {n : Nat} (G : SimpleGraph n) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | [], acc => acc
  | (u, v) :: rest, acc =>
    if G.adj u v && !(u ∈ endpoints acc) && !(v ∈ endpoints acc) then
      greedyLoop G rest ((u, v) :: acc)
    else
      greedyLoop G rest acc

/-- Greedy maximal matching algorithm on `G`. -/
def greedyMaximalMatching {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  greedyLoop G (allPairs n) []

/-- The Gavril–Yannakakis 2-approximation algorithm for Minimum Vertex Cover. -/
def approxVertexCover {n : Nat} (G : SimpleGraph n) : List (Fin n) :=
  endpoints (greedyMaximalMatching G)

private theorem mem_allPairs {n : Nat} (u v : Fin n) : (u, v) ∈ allPairs n := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨u, List.mem_finRange u, v, List.mem_finRange v, rfl⟩

private theorem greedyLoop_endpoints_mono {n : Nat} (G : SimpleGraph n)
    (edges acc : List (Fin n × Fin n)) :
    ∀ x ∈ endpoints acc, x ∈ endpoints (greedyLoop G edges acc) := by
  induction edges generalizing acc with
  | nil => intro x hx; exact hx
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [greedyLoop]
    split
    · intro x hx
      apply ih ((u, v) :: acc)
      simp [endpoints, hx]
    · exact ih acc

private theorem greedyLoop_spec {n : Nat} (G : SimpleGraph n)
    (edges acc : List (Fin n × Fin n)) (hacc : IsMatching G acc) :
    IsMatching G (greedyLoop G edges acc) ∧
    (∀ e ∈ edges, G.adj e.1 e.2 = true →
      e.1 ∈ endpoints (greedyLoop G edges acc) ∨ e.2 ∈ endpoints (greedyLoop G edges acc)) := by
  induction edges generalizing acc with
  | nil =>
    exact ⟨hacc, fun _ h => by cases h⟩
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [greedyLoop]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      rcases hcond with ⟨⟨hadj, hu⟩, hv⟩
      have hne : u ≠ v := by
        intro heq; subst heq; rw [G.loopless] at hadj; cases hadj
      have hacc' : IsMatching G ((u, v) :: acc) := by
        constructor
        · intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with rfl | htl
          · exact hadj
          · exact hacc.1 e' htl
        · simp only [endpoints, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hne, hu⟩, hv, hacc.2⟩
      have ⟨hM, hcov⟩ := ih ((u, v) :: acc) hacc'
      refine ⟨hM, ?_⟩
      intro e' he' hadj'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | htl
      · left
        exact greedyLoop_endpoints_mono G rest ((u, v) :: acc) u (by simp [endpoints])
      · exact hcov e' htl hadj'
    · rename_i hcond
      have ⟨hM, hcov⟩ := ih acc hacc
      refine ⟨hM, ?_⟩
      intro e' he' hadj'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | htl
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        by_cases hu : u ∈ endpoints acc
        · exact Or.inl (greedyLoop_endpoints_mono G rest acc u hu)
        · by_cases hv : v ∈ endpoints acc
          · exact Or.inr (greedyLoop_endpoints_mono G rest acc v hv)
          · exact absurd ⟨⟨hadj', hu⟩, hv⟩ hcond
      · exact hcov e' htl hadj'

/-- `greedyMaximalMatching G` always produces a maximal matching of `G`. -/
theorem greedyMaximalMatching_is_maximal {n : Nat} (G : SimpleGraph n) :
    IsMaximalMatching G (greedyMaximalMatching G) := by
  have hnil : IsMatching G ([] : List (Fin n × Fin n)) :=
    ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  have ⟨hM, hcov⟩ := greedyLoop_spec G (allPairs n) [] hnil
  refine ⟨hM, ?_⟩
  intro u v hadj hM'
  have hmem := hcov (u, v) (mem_allPairs u v) hadj
  have hnd := hM'.2
  simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hmem with hu | hv
  · exact hnd.1.2 hu
  · exact hnd.2.1 hv

/-- End-to-end correctness of the greedy 2-approximation algorithm:
    `approxVertexCover G` is a duplicate-free vertex cover of size at most `2 * |C*|`
    for every vertex cover `C*` of `G`. -/
theorem approxVertexCover_correct {n : Nat} (G : SimpleGraph n) (C : List (Fin n))
    (hC : IsVertexCover G C) :
    IsVertexCover G (approxVertexCover G) ∧
    (approxVertexCover G).Nodup ∧
    (approxVertexCover G).length ≤ 2 * C.length := by
  have h := maximal_matching_two_approx G (greedyMaximalMatching G) C
              (greedyMaximalMatching_is_maximal G) hC
  exact ⟨h.1, h.2.1, h.2.2.2⟩

#print axioms matching_le_vertex_cover
#print axioms maximal_matching_endpoints_is_vertex_cover
#print axioms maximal_matching_two_approx
#print axioms greedyMaximalMatching_is_maximal
#print axioms approxVertexCover_correct

end Algorithms.VertexCoverApprox
