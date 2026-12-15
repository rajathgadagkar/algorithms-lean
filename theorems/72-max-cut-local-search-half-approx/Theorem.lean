/-
  Theorem 72: Max-Cut 1/2-Approximation via Local-Search Flip
  (Sahni & Gonzalez, 1976)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.MaxCutLocalSearch

/-- A finite simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u, adj u u = false
  symm : ∀ u v, adj u v = adj v u

/-- A cut assigns each vertex to one of two sides (`false` or `true`). -/
abbrev Cut (n : Nat) := Fin n → Bool

/-- Flipping a single vertex `v` moves it to the opposite side of the cut. -/
def flipVertex {n : Nat} (S : Cut n) (v : Fin n) : Cut n :=
  fun u => if u = v then !S v else S u

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- Sum of a `Nat`-valued function over all `v : Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  listSum (List.finRange n) f

/-- Number of undirected edges `{u, v}` (`u < v`) in `G`. -/
def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin (fun u => sumFin (fun v => if u.val < v.val && G.adj u v then 1 else 0))

/-- Number of undirected edges crossing the cut `S`. -/
def cutSize {n : Nat} (G : SimpleGraph n) (S : Cut n) : Nat :=
  sumFin (fun u => sumFin (fun v =>
    if u.val < v.val && G.adj u v && (S u != S v) then 1 else 0))

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  sumFin (fun v => if G.adj u v then 1 else 0)

/-- Number of edges incident to `u` crossing the cut `S`. -/
def cutDeg {n : Nat} (G : SimpleGraph n) (S : Cut n) (u : Fin n) : Nat :=
  sumFin (fun v => if G.adj u v && (S u != S v) then 1 else 0)

/-- Number of edges incident to `u` with both endpoints on the same side of `S`. -/
def sameDeg {n : Nat} (G : SimpleGraph n) (S : Cut n) (u : Fin n) : Nat :=
  sumFin (fun v => if G.adj u v && (S u == S v) then 1 else 0)

/-- A cut `S` is locally optimal if flipping no single vertex strictly increases `cutSize`. -/
def IsLocallyOptimal {n : Nat} (G : SimpleGraph n) (S : Cut n) : Prop :=
  ∀ v : Fin n, cutSize G (flipVertex S v) ≤ cutSize G S

/-! ### Part 1: Finite Summation & Handshaking Lemmas -/

theorem listSum_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, ih]
    omega

theorem listSum_scale {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.mul_add]

theorem listSum_zero {α : Type} (l : List α) : listSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [listSum, ih]

theorem listSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun x => listSum l₂ (fun y => f x y)) =
      listSum l₂ (fun y => listSum l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil =>
    simp [listSum, listSum_zero]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, ← listSum_add]

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ v, f v = g v) :
    sumFin f = sumFin g :=
  listSum_congr _ f g (fun x _ => h x)

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ v, f v ≤ g v) :
    sumFin f ≤ sumFin g :=
  listSum_le _ f g (fun x _ => h x)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun v => f v + g v) = sumFin f + sumFin g :=
  listSum_add _ f g

theorem sumFin_scale {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun v => c * f v) = c * sumFin f :=
  listSum_scale _ c f

theorem sumFin_comm {n : Nat} (f : Fin n → Fin n → Nat) :
    sumFin (fun u => sumFin (fun v => f u v)) =
      sumFin (fun v => sumFin (fun u => f u v)) :=
  listSum_comm _ _ f

/-- Every cut has size at most the total number of edges in `G`. -/
theorem cutSize_le_edgeCount {n : Nat} (G : SimpleGraph n) (S : Cut n) :
    cutSize G S ≤ edgeCount G := by
  apply sumFin_le; intro u
  apply sumFin_le; intro v
  cases h1 : (u.val < v.val && G.adj u v) <;> cases h2 : (S u != S v) <;> simp

/-- General handshaking identity for any symmetric loopless boolean relation `P`. -/
theorem sumFin_symm_pairs {n : Nat} (P : Fin n → Fin n → Bool)
    (hloop : ∀ u, P u u = false) (hsymm : ∀ u v, P u v = P v u) :
    sumFin (fun u => sumFin (fun v => if P u v then 1 else 0)) =
      2 * sumFin (fun u => sumFin (fun v => if u.val < v.val && P u v then 1 else 0)) := by
  have hsplit : ∀ u v : Fin n,
      (if P u v then 1 else 0) =
        (if u.val < v.val && P u v then 1 else 0) +
        (if v.val < u.val && P u v then 1 else 0) := by
    intro u v
    by_cases hlt : u.val < v.val
    · have hngt : ¬ (v.val < u.val) := by omega
      simp [hlt, hngt]
    · by_cases hgt : v.val < u.val
      · simp [hlt, hgt]
      · have heq : u = v := Fin.ext (by omega)
        subst heq
        simp [hloop]
  have h1 :
      sumFin (fun u => sumFin (fun v => if P u v then 1 else 0)) =
        sumFin (fun u => sumFin (fun v => if u.val < v.val && P u v then 1 else 0)) +
        sumFin (fun u => sumFin (fun v => if v.val < u.val && P u v then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    exact hsplit u v
  have h2 :
      sumFin (fun u => sumFin (fun v => if v.val < u.val && P u v then 1 else 0)) =
        sumFin (fun u => sumFin (fun v => if u.val < v.val && P u v then 1 else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro v
    apply sumFin_congr; intro u
    rw [hsymm u v]
  rw [h1, h2]
  omega

/-- Degree handshaking lemma: `∑_u deg(u) = 2 * |E|`. -/
theorem handshaking_deg {n : Nat} (G : SimpleGraph n) :
    sumFin (deg G) = 2 * edgeCount G :=
  sumFin_symm_pairs G.adj G.loopless G.symm

/-- Cut-degree handshaking lemma: `∑_u cutDeg(u) = 2 * cutSize(S)`. -/
theorem handshaking_cutDeg {n : Nat} (G : SimpleGraph n) (S : Cut n) :
    sumFin (cutDeg G S) = 2 * cutSize G S := by
  have hloop : ∀ u, (G.adj u u && (S u != S u)) = false := by
    intro u; simp [G.loopless u]
  have hsymm : ∀ u v, (G.adj u v && (S u != S v)) = (G.adj v u && (S v != S u)) := by
    intro u v
    rw [G.symm u v]
    cases S u <;> cases S v <;> rfl
  have h := sumFin_symm_pairs (fun u v => G.adj u v && (S u != S v)) hloop hsymm
  unfold cutDeg cutSize
  rw [h]
  congr 1
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  rw [Bool.and_assoc]

/-- Every edge incident to `u` is either a cut edge or a same-side edge. -/
theorem deg_eq_cutDeg_add_sameDeg {n : Nat} (G : SimpleGraph n) (S : Cut n) (u : Fin n) :
    deg G u = cutDeg G S u + sameDeg G S u := by
  unfold deg cutDeg sameDeg
  rw [← sumFin_add]
  apply sumFin_congr; intro v
  cases G.adj u v <;> cases S u <;> cases S v <;> rfl

/-! ### Part 2: Single-Vertex Flip Gain Formula -/

/-- Flipping vertex `v` changes `cutSize` by `sameDeg(v) - cutDeg(v)`:
    `cutSize G (flipVertex S v) + cutDeg G S v = cutSize G S + sameDeg G S v`. -/
theorem cutSize_flip {n : Nat} (G : SimpleGraph n) (S : Cut n) (v : Fin n) :
    cutSize G (flipVertex S v) + cutDeg G S v = cutSize G S + sameDeg G S v := by
  have hdouble :
      2 * cutSize G (flipVertex S v) + 2 * cutDeg G S v =
        2 * cutSize G S + 2 * sameDeg G S v := by
    rw [← handshaking_cutDeg G (flipVertex S v), ← handshaking_cutDeg G S]
    -- Compare ordered pairs `(u, w)` before and after flipping `v`
    have hpair : ∀ u w : Fin n,
        (if G.adj u w && (flipVertex S v u != flipVertex S v w) then 1 else 0) +
        (if u = v ∧ G.adj v w && (S v != S w) then 1 else 0) +
        (if w = v ∧ G.adj u v && (S u != S v) then 1 else 0) =
        (if G.adj u w && (S u != S w) then 1 else 0) +
        (if u = v ∧ G.adj v w && (S v == S w) then 1 else 0) +
        (if w = v ∧ G.adj u v && (S u == S v) then 1 else 0) := by
      intro u w
      by_cases huv : u = v <;> by_cases hwv : w = v
      · subst huv; subst hwv
        simp [G.loopless]
      · subst huv
        simp only [flipVertex, ite_true, hwv, ite_false, true_and, false_and]
        cases G.adj u w <;> cases S u <;> cases S w <;> rfl
      · subst hwv
        simp only [flipVertex, huv, ite_false, ite_true, false_and, true_and]
        cases G.adj u w <;> cases S u <;> cases S w <;> rfl
      · simp only [flipVertex, huv, hwv, ite_false, false_and]
    -- Helper: sum of Kronecker delta `if u = v then f v else 0` over `u : Fin n`
    have hdelta : ∀ (f : Fin n → Nat),
        sumFin (fun u => if u = v then f u else 0) = f v := by
      intro f
      unfold sumFin
      have hgen : ∀ (l : List (Fin n)), l.Nodup → v ∈ l →
          listSum l (fun u => if u = v then f u else 0) = f v := by
        intro l hnd hmem
        induction l with
        | nil => contradiction
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [listSum]
          by_cases hxv : x = v
          · subst hxv
            simp only [ite_true]
            have hzero : listSum xs (fun u => if u = x then f u else 0) = 0 := by
              have : ∀ y ∈ xs, (if y = x then f y else 0) = 0 := by
                intro y hy
                have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
                simp [hne]
              rw [listSum_congr xs _ (fun _ => 0) this, listSum_zero]
            omega
          · simp only [hxv, ite_false, Nat.zero_add]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact absurd rfl hxv
            · exact ih hnd.2 hmem'
      exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
    have hsum1 :
        sumFin (fun u => sumFin (fun w =>
          if u = v ∧ G.adj v w && (S v != S w) then 1 else 0)) = cutDeg G S v := by
      have hrew : ∀ u : Fin n,
          sumFin (fun w => if u = v ∧ G.adj v w && (S v != S w) then 1 else 0) =
            if u = v then cutDeg G S u else 0 := by
        intro u
        by_cases huv : u = v
        · subst huv; simp [cutDeg]
        · simp only [huv, false_and, ite_false]
          have : ∀ (l : List (Fin n)), listSum l (fun _ => 0) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih]
          exact this (List.finRange n)
      rw [sumFin_congr _ _ hrew, hdelta (cutDeg G S)]
    have hsum2 :
        sumFin (fun u => sumFin (fun w =>
          if w = v ∧ G.adj u v && (S u != S v) then 1 else 0)) = cutDeg G S v := by
      rw [sumFin_comm]
      have hrew : ∀ w : Fin n,
          sumFin (fun u => if w = v ∧ G.adj u v && (S u != S v) then 1 else 0) =
            if w = v then cutDeg G S w else 0 := by
        intro w
        by_cases hwv : w = v
        · subst hwv
          simp only [true_and, ite_true, cutDeg]
          apply sumFin_congr; intro u
          rw [G.symm u w]
          cases S u <;> cases S w <;> rfl
        · simp only [hwv, false_and, ite_false]
          have : ∀ (l : List (Fin n)), listSum l (fun _ => 0) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih]
          exact this (List.finRange n)
      rw [sumFin_congr _ _ hrew, hdelta (cutDeg G S)]
    have hsum3 :
        sumFin (fun u => sumFin (fun w =>
          if u = v ∧ G.adj v w && (S v == S w) then 1 else 0)) = sameDeg G S v := by
      have hrew : ∀ u : Fin n,
          sumFin (fun w => if u = v ∧ G.adj v w && (S v == S w) then 1 else 0) =
            if u = v then sameDeg G S u else 0 := by
        intro u
        by_cases huv : u = v
        · subst huv; simp [sameDeg]
        · simp only [huv, false_and, ite_false]
          have : ∀ (l : List (Fin n)), listSum l (fun _ => 0) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih]
          exact this (List.finRange n)
      rw [sumFin_congr _ _ hrew, hdelta (sameDeg G S)]
    have hsum4 :
        sumFin (fun u => sumFin (fun w =>
          if w = v ∧ G.adj u v && (S u == S v) then 1 else 0)) = sameDeg G S v := by
      rw [sumFin_comm]
      have hrew : ∀ w : Fin n,
          sumFin (fun u => if w = v ∧ G.adj u v && (S u == S v) then 1 else 0) =
            if w = v then sameDeg G S w else 0 := by
        intro w
        by_cases hwv : w = v
        · subst hwv
          simp only [true_and, ite_true, sameDeg]
          apply sumFin_congr; intro u
          rw [G.symm u w]
          cases S u <;> cases S w <;> rfl
        · simp only [hwv, false_and, ite_false]
          have : ∀ (l : List (Fin n)), listSum l (fun _ => 0) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih]
          exact this (List.finRange n)
      rw [sumFin_congr _ _ hrew, hdelta (sameDeg G S)]
    have htot := sumFin_congr
      (fun u => sumFin (fun w =>
        (if G.adj u w && (flipVertex S v u != flipVertex S v w) then 1 else 0) +
        (if u = v ∧ G.adj v w && (S v != S w) then 1 else 0) +
        (if w = v ∧ G.adj u v && (S u != S v) then 1 else 0)))
      (fun u => sumFin (fun w =>
        (if G.adj u w && (S u != S w) then 1 else 0) +
        (if u = v ∧ G.adj v w && (S v == S w) then 1 else 0) +
        (if w = v ∧ G.adj u v && (S u == S v) then 1 else 0)))
      (fun u => sumFin_congr _ _ (fun w => hpair u w))
    simp only [sumFin_add] at htot
    rw [hsum1, hsum2, hsum3, hsum4] at htot
    unfold cutDeg at htot ⊢
    omega
  omega

/-! ### Part 3: Greedy 1-Flip Local Search & Termination -/

/-- Search a list of vertices for one whose flip strictly increases `cutSize`. -/
def findImprovingIn {n : Nat} (G : SimpleGraph n) (S : Cut n) : List (Fin n) → Option (Fin n)
  | [] => none
  | v :: vs =>
    if cutSize G S < cutSize G (flipVertex S v) then some v
    else findImprovingIn G S vs

/-- Find an improving vertex across all vertices `Fin n`, if any exists. -/
def findImprovingVertex {n : Nat} (G : SimpleGraph n) (S : Cut n) : Option (Fin n) :=
  findImprovingIn G S (List.finRange n)

theorem findImprovingIn_some {n : Nat} (G : SimpleGraph n) (S : Cut n)
    (l : List (Fin n)) (v : Fin n) (h : findImprovingIn G S l = some v) :
    cutSize G S < cutSize G (flipVertex S v) := by
  induction l with
  | nil => simp [findImprovingIn] at h
  | cons x xs ih =>
    simp only [findImprovingIn] at h
    split at h
    · rename_i hlt
      injection h with hxv
      subst hxv
      exact hlt
    · exact ih h

theorem findImprovingIn_none {n : Nat} (G : SimpleGraph n) (S : Cut n)
    (l : List (Fin n)) (h : findImprovingIn G S l = none) :
    ∀ v ∈ l, cutSize G (flipVertex S v) ≤ cutSize G S := by
  induction l with
  | nil => intro v hv; contradiction
  | cons x xs ih =>
    simp only [findImprovingIn] at h
    split at h
    · contradiction
    · rename_i hnot
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · exact ih h v hv'

/-- Greedy 1-flip local search for Max-Cut, terminating by strong induction on
    the potential `edgeCount G - cutSize G S`. -/
def localSearchMaxCut {n : Nat} (G : SimpleGraph n) (S : Cut n) : Cut n :=
  match _h : findImprovingVertex G S with
  | none => S
  | some v => localSearchMaxCut G (flipVertex S v)
termination_by edgeCount G - cutSize G S
decreasing_by
  have hlt : cutSize G S < cutSize G (flipVertex S v) :=
    findImprovingIn_some G S (List.finRange n) v _h
  have hle : cutSize G (flipVertex S v) ≤ edgeCount G :=
    cutSize_le_edgeCount G (flipVertex S v)
  omega

/-- (1) Local Optimality: `localSearchMaxCut` terminates at a locally optimal cut
    whose cut size is at least that of the initial cut `S`. -/
theorem localSearchMaxCut_locally_optimal {n : Nat} (G : SimpleGraph n) (S : Cut n) :
    IsLocallyOptimal G (localSearchMaxCut G S) ∧
      cutSize G S ≤ cutSize G (localSearchMaxCut G S) := by
  unfold localSearchMaxCut
  split
  · rename_i hnone
    refine ⟨?_, Nat.le_refl _⟩
    intro v
    exact findImprovingIn_none G S (List.finRange n) hnone v (List.mem_finRange v)
  · rename_i v hsome
    have hlt : cutSize G S < cutSize G (flipVertex S v) :=
      findImprovingIn_some G S (List.finRange n) v hsome
    have hle : cutSize G (flipVertex S v) ≤ edgeCount G :=
      cutSize_le_edgeCount G (flipVertex S v)
    have ih := localSearchMaxCut_locally_optimal G (flipVertex S v)
    exact ⟨ih.1, Nat.le_trans (Nat.le_of_lt hlt) ih.2⟩
termination_by edgeCount G - cutSize G S
decreasing_by omega

/-! ### Part 4: Degree Handshaking & 1/2-Approximation Guarantee -/

/-- At any locally optimal cut `S`, every vertex has at least half its incident
    edges crossing the cut: `deg G v ≤ 2 * cutDeg G S v`. -/
theorem locally_optimal_deg_bound {n : Nat} (G : SimpleGraph n) (S : Cut n)
    (hopt : IsLocallyOptimal G S) (v : Fin n) :
    deg G v ≤ 2 * cutDeg G S v := by
  have hflip := cutSize_flip G S v
  have hle := hopt v
  have hdeg := deg_eq_cutDeg_add_sameDeg G S v
  omega

/-- (2a) Edge-Count Half-Approximation: at any locally optimal cut `S`,
    `2 * cutSize G S ≥ edgeCount G`. -/
theorem locally_optimal_half_edges {n : Nat} (G : SimpleGraph n) (S : Cut n)
    (hopt : IsLocallyOptimal G S) :
    edgeCount G ≤ 2 * cutSize G S := by
  have hsum : sumFin (deg G) ≤ sumFin (fun v => 2 * cutDeg G S v) :=
    sumFin_le _ _ (fun v => locally_optimal_deg_bound G S hopt v)
  rw [handshaking_deg G, sumFin_scale, handshaking_cutDeg G S] at hsum
  omega

/-- (2b) Max-Cut 1/2-Approximation Theorem (Sahni–Gonzalez 1976):
    Starting from any initial cut `S₀`, `localSearchMaxCut G S₀` produces a locally
    optimal cut `S` satisfying `2 * cutSize G S ≥ edgeCount G` and
    `2 * cutSize G S ≥ cutSize G S'` for EVERY cut `S'`. -/
theorem max_cut_local_search_half_approx {n : Nat} (G : SimpleGraph n) (S₀ : Cut n) :
    let S := localSearchMaxCut G S₀
    IsLocallyOptimal G S ∧
      edgeCount G ≤ 2 * cutSize G S ∧
      ∀ S' : Cut n, cutSize G S' ≤ 2 * cutSize G S := by
  have hloc := (localSearchMaxCut_locally_optimal G S₀).1
  have hedge := locally_optimal_half_edges G (localSearchMaxCut G S₀) hloc
  refine ⟨hloc, hedge, fun S' => Nat.le_trans (cutSize_le_edgeCount G S') hedge⟩

end Algorithms.MaxCutLocalSearch

#print axioms Algorithms.MaxCutLocalSearch.handshaking_deg
#print axioms Algorithms.MaxCutLocalSearch.cutSize_flip
#print axioms Algorithms.MaxCutLocalSearch.localSearchMaxCut_locally_optimal
#print axioms Algorithms.MaxCutLocalSearch.locally_optimal_half_edges
#print axioms Algorithms.MaxCutLocalSearch.max_cut_local_search_half_approx
