/-
  Theorem 17: Dijkstra's Algorithm — Non-Negative Shortest-Path Optimality (Dijkstra 1959)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `dijkstra_invariant_preserved`: After any number of iterations `k`, every settled vertex
     has its exact true shortest-path distance, every finite tentative distance is realized by
     a valid walk from `s`, and every outgoing edge from a settled vertex is relaxed.
  2. `dijkstra_optimal_reachable`: After `n` iterations, every vertex reachable from `s` has
     `dist v = some d` where `d` is the exact minimum walk weight from `s` to `v`.
  3. `dijkstra_unreachable_none`: After `n` iterations, every vertex unreachable from `s`
     remains `dist v = none`.
  4. `dijkstra_total_optimality`: Combined characterization of `dijkstraRun G s n`.
-/

namespace Algorithms.DijkstraShortestPaths

/-- A weighted directed graph on vertex set `Fin n` with non-negative (`Nat`) edge weights. -/
structure WDiGraph (n : Nat) where
  weight : Fin n → Fin n → Option Nat

/-- A directed walk from `u` to `v` of total weight `d` in `G`. -/
inductive Walk {n : Nat} (G : WDiGraph n) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk G u u 0
  | snoc {u v w : Fin n} {d wt : Nat} :
      Walk G u v d → G.weight v w = some wt → Walk G u w (d + wt)

/-- `d` is the exact shortest-path distance from `s` to `v` in `G`. -/
def IsShortestDist {n : Nat} (G : WDiGraph n) (s v : Fin n) (d : Nat) : Prop :=
  Walk G s v d ∧ ∀ d' : Nat, Walk G s v d' → d ≤ d'

/-- Vertex `v` is unreachable from `s` in `G`. -/
def Unreachable {n : Nat} (G : WDiGraph n) (s v : Fin n) : Prop :=
  ∀ d : Nat, ¬ Walk G s v d

/-- Ordering on `Option Nat` where `none` represents `+∞`. -/
def leOpt : Option Nat → Option Nat → Prop
  | some a, some b => a ≤ b
  | some _, none => True
  | none, some _ => False
  | none, none => True

/-- Minimum of two `Option Nat` distances (`none` is `+∞`). -/
def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => if a ≤ b then some a else some b

theorem leOpt_refl (x : Option Nat) : leOpt x x := by
  cases x <;> simp [leOpt]

theorem leOpt_trans {x y z : Option Nat} (h1 : leOpt x y) (h2 : leOpt y z) : leOpt x z := by
  cases x <;> cases y <;> cases z <;> simp [leOpt] at h1 h2 ⊢
  exact Nat.le_trans h1 h2

theorem minOpt_le_left (a b : Option Nat) : leOpt (minOpt a b) a := by
  cases a with
  | none => cases b <;> simp [minOpt, leOpt]
  | some a =>
    cases b with
    | none => simp [minOpt, leOpt]
    | some b =>
      by_cases h : a ≤ b
      · simp [minOpt, leOpt, h]
      · simp only [minOpt, h, ↓reduceIte, leOpt]; omega

theorem minOpt_le_right (a b : Option Nat) : leOpt (minOpt a b) b := by
  cases a with
  | none => cases b <;> simp [minOpt, leOpt]
  | some a =>
    cases b with
    | none => simp [minOpt, leOpt]
    | some b =>
      by_cases h : a ≤ b
      · simp [minOpt, leOpt, h]
      · simp [minOpt, leOpt, h]

theorem minOpt_eq_left_of_le {a b : Option Nat} (h : leOpt a b) : minOpt a b = a := by
  cases a <;> cases b <;> simp [minOpt, leOpt] at h ⊢
  omega

/-- State of Dijkstra's algorithm: settled set and tentative distances. -/
structure DijkstraState (n : Nat) where
  settled : Fin n → Bool
  dist : Fin n → Option Nat

/-- Initial state from source `s`: nothing settled, `dist s = some 0`, all others `none`. -/
def initState {n : Nat} (s : Fin n) : DijkstraState n where
  settled := fun _ => false
  dist := fun v => if v = s then some 0 else none

/-- Auxiliary scan over vertices `< k` to find an unsettled vertex with minimum tentative distance. -/
def findMinBelow {n : Nat} (st : DijkstraState n) : (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let best := findMinBelow st k (Nat.le_of_succ_le hk)
    let v : Fin n := ⟨k, hk⟩
    if st.settled v then
      best
    else
      match st.dist v with
      | none => best
      | some dv =>
        match best with
        | none => some v
        | some u =>
          match st.dist u with
          | none => some v
          | some du => if dv < du then some v else some u

/-- Select an unsettled vertex with minimum finite tentative distance, if one exists. -/
def findMinUnsettled {n : Nat} (st : DijkstraState n) : Option (Fin n) :=
  findMinBelow st n (Nat.le_refl n)

/-- Settle vertex `u` (at distance `d`) and relax all outgoing edges from `u`. -/
def relax {n : Nat} (G : WDiGraph n) (st : DijkstraState n) (u : Fin n) (d : Nat) :
    DijkstraState n where
  settled := fun v => st.settled v || (v == u)
  dist := fun v =>
    match G.weight u v with
    | none => st.dist v
    | some w => minOpt (st.dist v) (some (d + w))

/-- Single iteration of Dijkstra's greedy settling loop. -/
def dijkstraStep {n : Nat} (G : WDiGraph n) (st : DijkstraState n) : DijkstraState n :=
  match findMinUnsettled st with
  | none => st
  | some u =>
    match st.dist u with
    | none => st
    | some d => relax G st u d

/-- Run `k` iterations of Dijkstra's algorithm from source `s`. -/
def dijkstraRun {n : Nat} (G : WDiGraph n) (s : Fin n) : Nat → DijkstraState n
  | 0 => initState s
  | k + 1 => dijkstraStep G (dijkstraRun G s k)

/-! ### Properties of `findMinUnsettled` -/

private theorem findMinBelow_spec {n : Nat} (st : DijkstraState n) :
    ∀ (k : Nat) (hk : k ≤ n),
      match findMinBelow st k hk with
      | none => ∀ v : Fin n, v.val < k → st.settled v = false → st.dist v = none
      | some u =>
        u.val < k ∧ st.settled u = false ∧ (∃ du : Nat, st.dist u = some du) ∧
        (∀ v : Fin n, v.val < k → st.settled v = false → leOpt (st.dist u) (st.dist v))
  | 0, _ => by
    intro v hv
    exact absurd hv (Nat.not_lt_zero v.val)
  | k + 1, hk => by
    unfold findMinBelow
    have ih := findMinBelow_spec st k (Nat.le_of_succ_le hk)
    let v : Fin n := ⟨k, hk⟩
    cases hsv : st.settled v
    · simp only [v, hsv, Bool.false_eq_true, ↓reduceIte]
      cases hdv : st.dist v with
      | none =>
        cases hbest : findMinBelow st k (Nat.le_of_succ_le hk) with
        | none =>
          rw [hbest] at ih
          intro w hw hsw
          by_cases hwk : w.val = k
          · have hweq : w = v := Fin.ext hwk
            rw [hweq]; exact hdv
          · exact ih w (by omega) hsw
        | some u =>
          rw [hbest] at ih
          rcases ih with ⟨huk, hsu, hdu, hmin⟩
          refine ⟨Nat.lt_succ_of_lt huk, hsu, hdu, ?_⟩
          intro w hw hsw
          by_cases hwk : w.val = k
          · have hweq : w = v := Fin.ext hwk
            rw [hweq, hdv]
            rcases hdu with ⟨du, hdu⟩
            rw [hdu]; trivial
          · exact hmin w (by omega) hsw
      | some dv =>
        cases hbest : findMinBelow st k (Nat.le_of_succ_le hk) with
        | none =>
          rw [hbest] at ih
          refine ⟨Nat.lt_succ_self k, hsv, ⟨dv, hdv⟩, ?_⟩
          intro w hw hsw
          by_cases hwk : w.val = k
          · have hweq : w = v := Fin.ext hwk
            rw [hweq]; exact leOpt_refl _
          · have hw_none := ih w (by omega) hsw
            rw [hdv, hw_none]; trivial
        | some u =>
          rw [hbest] at ih
          rcases ih with ⟨huk, hsu, ⟨du, hdu⟩, hmin⟩
          simp only [hdu]
          by_cases hlt : dv < du
          · simp only [hlt, ↓reduceIte]
            refine ⟨Nat.lt_succ_self k, hsv, ⟨dv, hdv⟩, ?_⟩
            intro w hw hsw
            by_cases hwk : w.val = k
            · have hweq : w = v := Fin.ext hwk
              rw [hweq]; exact leOpt_refl _
            · have hle_uw := hmin w (by omega) hsw
              have hle_vu : leOpt (st.dist v) (st.dist u) := by
                rw [hdv, hdu]; exact Nat.le_of_lt hlt
              exact leOpt_trans hle_vu hle_uw
          · simp only [hlt, ↓reduceIte]
            refine ⟨Nat.lt_succ_of_lt huk, hsu, ⟨du, hdu⟩, ?_⟩
            intro w hw hsw
            by_cases hwk : w.val = k
            · have hweq : w = v := Fin.ext hwk
              rw [hweq, hdu, hdv]
              simp only [leOpt]
              omega
            · exact hmin w (by omega) hsw
    · simp only [v, hsv, ↓reduceIte]
      cases hbest : findMinBelow st k (Nat.le_of_succ_le hk) with
      | none =>
        rw [hbest] at ih
        intro w hw hsw
        by_cases hwk : w.val = k
        · have hweq : w = v := Fin.ext hwk
          rw [hweq, hsv] at hsw
          exact Bool.noConfusion hsw
        · exact ih w (by omega) hsw
      | some u =>
        rw [hbest] at ih
        rcases ih with ⟨huk, hsu, hdu, hmin⟩
        refine ⟨Nat.lt_succ_of_lt huk, hsu, hdu, ?_⟩
        intro w hw hsw
        by_cases hwk : w.val = k
        · have hweq : w = v := Fin.ext hwk
          rw [hweq, hsv] at hsw
          exact Bool.noConfusion hsw
        · exact hmin w (by omega) hsw

theorem findMinUnsettled_none {n : Nat} {st : DijkstraState n}
    (h : findMinUnsettled st = none) :
    ∀ v : Fin n, st.settled v = false → st.dist v = none := by
  have hspec := findMinBelow_spec st n (Nat.le_refl n)
  unfold findMinUnsettled at h
  rw [h] at hspec
  intro v hsv
  exact hspec v v.isLt hsv

theorem findMinUnsettled_some {n : Nat} {st : DijkstraState n} {u : Fin n}
    (h : findMinUnsettled st = some u) :
    st.settled u = false ∧ (∃ du : Nat, st.dist u = some du) ∧
    (∀ v : Fin n, st.settled v = false → leOpt (st.dist u) (st.dist v)) := by
  have hspec := findMinBelow_spec st n (Nat.le_refl n)
  unfold findMinUnsettled at h
  rw [h] at hspec
  exact ⟨hspec.2.1, hspec.2.2.1, fun v hsv => hspec.2.2.2 v v.isLt hsv⟩

/-! ### Key Walk-Splitting Lemma (First Unsettled Vertex) -/

/-- Any walk from a settled vertex `s` to an unsettled vertex `v` must cross from the
    settled set to the unsettled set via some edge `x → y` with total prefix weight
    at most the walk weight (using non-negativity of `Nat` edge weights). -/
theorem walk_first_unsettled {n : Nat} {G : WDiGraph n} {settled : Fin n → Bool}
    {s v : Fin n} {d : Nat} (hw : Walk G s v d)
    (hs : settled s = true) (hv : settled v = false) :
    ∃ x y : Fin n, ∃ dx w : Nat,
      settled x = true ∧ settled y = false ∧ G.weight x y = some w ∧
      Walk G s x dx ∧ dx + w ≤ d := by
  induction hw with
  | nil =>
    rw [hs] at hv
    exact Bool.noConfusion hv
  | snoc hwalk hedge ih =>
    rename_i a b da wt
    cases hsa : settled a
    · rcases ih hsa with ⟨x, y, dx, w, hx, hy, hxy, hwx, hle⟩
      exact ⟨x, y, dx, w, hx, hy, hxy, hwx, Nat.le_trans hle (Nat.le_add_right da wt)⟩
    · exact ⟨a, b, da, wt, hsa, hv, hedge, hwalk, Nat.le_refl _⟩

/-! ### Dijkstra's Loop Invariant -/

/-- The core invariant maintained at every step of Dijkstra's algorithm. -/
structure DijkstraInv {n : Nat} (G : WDiGraph n) (s : Fin n) (st : DijkstraState n) : Prop where
  /-- Every finite tentative distance is witnessed by an actual walk from `s`. -/
  sound : ∀ v : Fin n, ∀ d : Nat, st.dist v = some d → Walk G s v d
  /-- The source `s` always has tentative distance at most 0. -/
  source_bound : leOpt (st.dist s) (some 0)
  /-- Every settled vertex has its exact true shortest-path distance. -/
  settled_exact : ∀ v : Fin n, st.settled v = true →
    ∃ d : Nat, st.dist v = some d ∧ IsShortestDist G s v d
  /-- Every outgoing edge from a settled vertex has been relaxed. -/
  frontier_relaxed : ∀ x y : Fin n, ∀ dx w : Nat,
    st.settled x = true → st.dist x = some dx → G.weight x y = some w →
    leOpt (st.dist y) (some (dx + w))

theorem dijkstraInv_init {n : Nat} (G : WDiGraph n) (s : Fin n) :
    DijkstraInv G s (initState s) where
  sound := by
    intro v d hd
    simp only [initState] at hd
    split at hd
    · rename_i heq
      subst heq
      injection hd with hd'
      subst hd'
      exact Walk.nil v
    · nomatch hd
  source_bound := by
    simp [initState, leOpt]
  settled_exact := by
    intro v hv
    simp [initState] at hv
  frontier_relaxed := by
    intro x _ _ _ hx
    simp [initState] at hx

/-- Greedy Settling Lemma: the minimum-distance unsettled vertex `u` already has
    its exact true shortest-path distance. -/
theorem greedy_settle_optimal {n : Nat} {G : WDiGraph n} {s : Fin n} {st : DijkstraState n}
    (inv : DijkstraInv G s st) {u : Fin n} {du : Nat}
    (hmin : findMinUnsettled st = some u) (hdu : st.dist u = some du) :
    IsShortestDist G s u du := by
  rcases findMinUnsettled_some hmin with ⟨hu_uns, _, hle_all⟩
  refine ⟨inv.sound u du hdu, ?_⟩
  intro d' hwalk
  cases hss : st.settled s
  · -- Source `s` is not yet settled, so `dist u ≤ dist s ≤ 0 ≤ d'`
    have hle_us := hle_all s hss
    have hle_u0 := leOpt_trans hle_us inv.source_bound
    rw [hdu] at hle_u0
    simp only [leOpt] at hle_u0
    omega
  · -- Source `s` is settled, `u` is unsettled: find first unsettled vertex along the walk
    rcases walk_first_unsettled hwalk hss hu_uns with ⟨x, y, dx, w, hx_set, hy_uns, hxy, hwx, hle_d'⟩
    rcases inv.settled_exact x hx_set with ⟨dx_opt, hdx_opt, _, hdx_min⟩
    have hdx_le : dx_opt ≤ dx := hdx_min dx hwx
    have hfront := inv.frontier_relaxed x y dx_opt w hx_set hdx_opt hxy
    have hle_uy := hle_all y hy_uns
    have hle_u := leOpt_trans hle_uy hfront
    rw [hdu] at hle_u
    simp only [leOpt] at hle_u
    omega

/-- Helper: relaxing an edge cannot change the distance of a vertex that already has
    its exact shortest-path distance (since every relaxed value is realized by a walk). -/
private theorem relax_preserves_optimal {n : Nat} {G : WDiGraph n} {s : Fin n} {st : DijkstraState n}
    {u v : Fin n} {du dv : Nat}
    (hwu : Walk G s u du) (hdv : st.dist v = some dv) (hopt : IsShortestDist G s v dv) :
    (relax G st u du).dist v = some dv := by
  simp only [relax]
  cases hw : G.weight u v with
  | none => exact hdv
  | some w =>
    rw [hdv]
    apply minOpt_eq_left_of_le
    simp only [leOpt]
    exact hopt.2 (du + w) (Walk.snoc hwu hw)

/-- One step of Dijkstra's algorithm preserves `DijkstraInv`. -/
theorem dijkstraInv_step {n : Nat} {G : WDiGraph n} {s : Fin n} {st : DijkstraState n}
    (inv : DijkstraInv G s st) : DijkstraInv G s (dijkstraStep G st) := by
  unfold dijkstraStep
  cases hmin : findMinUnsettled st with
  | none => exact inv
  | some u =>
    dsimp only
    cases hdu : st.dist u with
    | none => exact inv
    | some du =>
      dsimp only
      have hopt_u : IsShortestDist G s u du := greedy_settle_optimal inv hmin hdu
      have hwu : Walk G s u du := hopt_u.1
      have hdist_le : ∀ v : Fin n, leOpt ((relax G st u du).dist v) (st.dist v) := by
        intro v
        simp only [relax]
        cases G.weight u v with
        | none => exact leOpt_refl _
        | some w => exact minOpt_le_left _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- sound
        intro v d hd
        simp only [relax] at hd
        cases hw : G.weight u v with
        | none =>
          rw [hw] at hd
          exact inv.sound v d hd
        | some w =>
          rw [hw] at hd
          cases hdv : st.dist v with
          | none =>
            rw [hdv] at hd
            simp [minOpt] at hd
            subst hd
            exact Walk.snoc hwu hw
          | some dv =>
            rw [hdv] at hd
            simp only [minOpt] at hd
            split at hd
            · injection hd with hd'
              subst hd'
              exact inv.sound v dv hdv
            · injection hd with hd'
              subst hd'
              exact Walk.snoc hwu hw
      · -- source_bound
        exact leOpt_trans (hdist_le s) inv.source_bound
      · -- settled_exact
        intro v hv
        simp only [relax, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with hv_old | hv_eq
        · rcases inv.settled_exact v hv_old with ⟨dv, hdv, hopt_v⟩
          exact ⟨dv, relax_preserves_optimal hwu hdv hopt_v, hopt_v⟩
        · subst hv_eq
          exact ⟨du, relax_preserves_optimal hwu hdu hopt_u, hopt_u⟩
      · -- frontier_relaxed
        intro x y dx w hx hdx hxy
        simp only [relax, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with hx_old | hx_eq
        · rcases inv.settled_exact x hx_old with ⟨dx_old, hdx_old, hopt_x⟩
          have hdx_same := relax_preserves_optimal hwu hdx_old hopt_x
          rw [hdx_same] at hdx
          injection hdx with hdx_eq
          subst hdx_eq
          exact leOpt_trans (hdist_le y) (inv.frontier_relaxed x y dx_old w hx_old hdx_old hxy)
        · subst hx_eq
          have hdu_same := relax_preserves_optimal hwu hdu hopt_u
          rw [hdu_same] at hdx
          injection hdx with hdx_eq
          subst hdx_eq
          simp only [relax, hxy]
          exact minOpt_le_right _ _

/-- `DijkstraInv` holds after any number of iterations `k`. -/
theorem dijkstra_invariant_preserved {n : Nat} (G : WDiGraph n) (s : Fin n) (k : Nat) :
    DijkstraInv G s (dijkstraRun G s k) := by
  induction k with
  | zero => exact dijkstraInv_init G s
  | succ k ih => exact dijkstraInv_step ih

/-! ### Termination & Settled-Count Argument (After `n` Iterations) -/

private def countSettledBelow {n : Nat} (S : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countSettledBelow S k (Nat.le_of_succ_le hk) + if S ⟨k, hk⟩ then 1 else 0

private def settledCount {n : Nat} (st : DijkstraState n) : Nat :=
  countSettledBelow st.settled n (Nat.le_refl n)

private theorem countSettledBelow_le {n : Nat} (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countSettledBelow S k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countSettledBelow
    have ih := countSettledBelow_le S k (Nat.le_of_succ_le hk)
    split <;> omega

private theorem settledCount_le {n : Nat} (st : DijkstraState n) : settledCount st ≤ n :=
  countSettledBelow_le st.settled n (Nat.le_refl n)

private theorem countSettledBelow_add_lt {n : Nat} (S : Fin n → Bool) (u : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ u.val →
    countSettledBelow (fun v => S v || (v == u)) k hk = countSettledBelow S k hk
  | 0, _, _ => rfl
  | k + 1, hk, hle => by
    unfold countSettledBelow
    rw [countSettledBelow_add_lt S u k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hle)]
    have hne : (⟨k, hk⟩ : Fin n) ≠ u := fun h => by
      have : k = u.val := congrArg Fin.val h
      omega
    simp [beq_false_of_ne hne]

private theorem countSettledBelow_add_ge {n : Nat} (S : Fin n → Bool) (u : Fin n)
    (hu : S u = false) :
    ∀ (k : Nat) (hk : k ≤ n), u.val < k →
    countSettledBelow (fun v => S v || (v == u)) k hk = countSettledBelow S k hk + 1
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero u.val)
  | k + 1, hk, hlt => by
    unfold countSettledBelow
    by_cases heq : k = u.val
    · have hveq : (⟨k, hk⟩ : Fin n) = u := Fin.ext heq
      rw [countSettledBelow_add_lt S u k (Nat.le_of_succ_le hk) (Nat.le_of_eq heq), hveq]
      simp [hu]
    · have hlt' : u.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin n) ≠ u := fun h => heq (congrArg Fin.val h)
      rw [countSettledBelow_add_ge S u hu k (Nat.le_of_succ_le hk) hlt']
      simp [beq_false_of_ne hne]
      split <;> omega

private theorem settledCount_relax {n : Nat} (G : WDiGraph n) (st : DijkstraState n)
    (u : Fin n) (d : Nat) (hu : st.settled u = false) :
    settledCount (relax G st u d) = settledCount st + 1 :=
  countSettledBelow_add_ge st.settled u hu n (Nat.le_refl n) u.isLt

private theorem countSettledBelow_eq_k_imp {n : Nat} (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countSettledBelow S k hk = k →
    ∀ v : Fin n, v.val < k → S v = true
  | 0, _, _, v, hv => absurd hv (Nat.not_lt_zero v.val)
  | k + 1, hk, heq, v, hv => by
    unfold countSettledBelow at heq
    have hle := countSettledBelow_le S k (Nat.le_of_succ_le hk)
    have hSk : S ⟨k, hk⟩ = true := by
      cases h : S ⟨k, hk⟩
      · simp [h] at heq; omega
      · rfl
    have heq' : countSettledBelow S k (Nat.le_of_succ_le hk) = k := by
      simp [hSk] at heq; omega
    by_cases hvk : v.val = k
    · have hveq : v = ⟨k, hk⟩ := Fin.ext hvk
      rw [hveq]; exact hSk
    · exact countSettledBelow_eq_k_imp S k (Nat.le_of_succ_le hk) heq' v (by omega)

/-- After `k` steps, either Dijkstra has already terminated (`findMinUnsettled = none`)
    or at least `k` vertices have been settled. -/
private theorem dijkstra_progress {n : Nat} (G : WDiGraph n) (s : Fin n) :
    ∀ k : Nat,
      findMinUnsettled (dijkstraRun G s k) = none ∨
      k ≤ settledCount (dijkstraRun G s k)
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rcases dijkstra_progress G s k with hdone | hcnt
    · left
      simp only [dijkstraRun, dijkstraStep, hdone]
    · cases hmin : findMinUnsettled (dijkstraRun G s k) with
      | none =>
        left
        simp only [dijkstraRun, dijkstraStep, hmin]
      | some u =>
        rcases findMinUnsettled_some hmin with ⟨hu_uns, ⟨du, hdu⟩, _⟩
        right
        simp only [dijkstraRun, dijkstraStep, hmin, hdu]
        rw [settledCount_relax G _ u du hu_uns]
        omega

/-- After `n` iterations, no unsettled vertex has a finite tentative distance. -/
theorem dijkstra_terminated_after_n {n : Nat} (G : WDiGraph n) (s : Fin n) :
    findMinUnsettled (dijkstraRun G s n) = none := by
  rcases dijkstra_progress G s n with hdone | hcnt
  · exact hdone
  · have hle := settledCount_le (dijkstraRun G s n)
    have heq : settledCount (dijkstraRun G s n) = n := by omega
    cases hmin : findMinUnsettled (dijkstraRun G s n) with
    | none => rfl
    | some u =>
      rcases findMinUnsettled_some hmin with ⟨hu_uns, _, _⟩
      have hu_set := countSettledBelow_eq_k_imp (dijkstraRun G s n).settled n (Nat.le_refl n) heq u u.isLt
      rw [hu_set] at hu_uns
      exact Bool.noConfusion hu_uns

/-! ### Main Optimality Theorems -/

/-- After `n` iterations, every vertex reachable from `s` has its exact shortest-path distance. -/
theorem dijkstra_optimal_reachable {n : Nat} (G : WDiGraph n) (s v : Fin n) {d0 : Nat}
    (hreach : Walk G s v d0) :
    ∃ d : Nat, (dijkstraRun G s n).dist v = some d ∧ IsShortestDist G s v d := by
  have inv := dijkstra_invariant_preserved G s n
  have hterm := dijkstra_terminated_after_n G s
  have hnone_uns := findMinUnsettled_none hterm
  cases hsv : (dijkstraRun G s n).settled v
  · exfalso
    cases hss : (dijkstraRun G s n).settled s
    · have hs_none := hnone_uns s hss
      have hsb := inv.source_bound
      rw [hs_none] at hsb
      exact hsb
    · rcases walk_first_unsettled hreach hss hsv with ⟨x, y, dx, w, hx_set, hy_uns, hxy, _, _⟩
      rcases inv.settled_exact x hx_set with ⟨dx_opt, hdx_opt, _⟩
      have hfront := inv.frontier_relaxed x y dx_opt w hx_set hdx_opt hxy
      have hy_none := hnone_uns y hy_uns
      rw [hy_none] at hfront
      exact hfront
  · exact inv.settled_exact v hsv

/-- After `n` iterations, every vertex unreachable from `s` remains `none`. -/
theorem dijkstra_unreachable_none {n : Nat} (G : WDiGraph n) (s v : Fin n)
    (hunreach : Unreachable G s v) :
    (dijkstraRun G s n).dist v = none := by
  have inv := dijkstra_invariant_preserved G s n
  cases hd : (dijkstraRun G s n).dist v with
  | none => rfl
  | some d => exact absurd (inv.sound v d hd) (hunreach d)

/-- Total Optimality of Dijkstra's Algorithm (Dijkstra 1959):
    After `n` iterations on a non-negative weighted graph of `n` vertices,
    `dist v = some d` iff `d` is the exact shortest-path distance from `s` to `v`,
    and `dist v = none` iff `v` is unreachable from `s`. -/
theorem dijkstra_total_optimality {n : Nat} (G : WDiGraph n) (s v : Fin n) :
    (∀ d : Nat, (dijkstraRun G s n).dist v = some d ↔ IsShortestDist G s v d) ∧
    ((dijkstraRun G s n).dist v = none ↔ Unreachable G s v) := by
  have inv := dijkstra_invariant_preserved G s n
  refine ⟨?_, ?_⟩
  · intro d
    constructor
    · intro hd
      rcases dijkstra_optimal_reachable G s v (inv.sound v d hd) with ⟨d', hd', hopt⟩
      rw [hd] at hd'
      injection hd' with heq
      subst heq
      exact hopt
    · intro hopt
      rcases dijkstra_optimal_reachable G s v hopt.1 with ⟨d', hd', hopt'⟩
      have hle1 : d ≤ d' := hopt.2 d' hopt'.1
      have hle2 : d' ≤ d := hopt'.2 d hopt.1
      have heq : d' = d := by omega
      rw [← heq]
      exact hd'
  · constructor
    · intro hnone d hw
      rcases dijkstra_optimal_reachable G s v hw with ⟨d', hd', _⟩
      rw [hnone] at hd'
      nomatch hd'
    · exact dijkstra_unreachable_none G s v

#print axioms dijkstra_invariant_preserved
#print axioms dijkstra_optimal_reachable
#print axioms dijkstra_unreachable_none
#print axioms dijkstra_total_optimality

end Algorithms.DijkstraShortestPaths
