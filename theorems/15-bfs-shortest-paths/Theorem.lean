namespace Algorithms.BFSShortestPaths

/-- A finite directed graph on `n` vertices represented by a Boolean adjacency matrix. -/
structure Digraph (n : Nat) where
  adj : Fin n → Fin n → Bool

/-- `PathOfLen G u v k` holds when there is a directed walk of length `k` from `u` to `v` in `G`. -/
inductive PathOfLen {n : Nat} (G : Digraph n) (u : Fin n) : Fin n → Nat → Prop where
  | zero : PathOfLen G u u 0
  | step {v w : Fin n} {k : Nat} :
      PathOfLen G u v k → G.adj v w = true → PathOfLen G u w (k + 1)

/-- `Reachable G s v` holds when there exists a directed path of some finite length from `s` to `v`. -/
def Reachable {n : Nat} (G : Digraph n) (s v : Fin n) : Prop :=
  ∃ k : Nat, PathOfLen G s v k

/-- `IsShortestDist G s v d` characterizes `d` as the exact shortest-path distance from `s` to `v`. -/
def IsShortestDist {n : Nat} (G : Digraph n) (s v : Fin n) (d : Nat) : Prop :=
  PathOfLen G s v d ∧ ∀ d' < d, ¬ PathOfLen G s v d'

/-- Concatenation of directed paths. -/
theorem PathOfLen.trans {n : Nat} {G : Digraph n} {u v w : Fin n} {k₁ k₂ : Nat}
    (p₁ : PathOfLen G u v k₁) (p₂ : PathOfLen G v w k₂) :
    PathOfLen G u w (k₁ + k₂) := by
  induction p₂ with
  | zero => simpa using p₁
  | step _ hadj ih => exact .step ih hadj

/-- Well-ordering principle on `Nat`: any inhabited predicate has a minimum witness. -/
theorem exists_min_nat (P : Nat → Prop) (k : Nat) (hk : P k) :
    ∃ d ≤ k, P d ∧ ∀ d' < d, ¬ P d' := by
  by_cases hlt : ∃ d < k, P d
  · rcases hlt with ⟨d, hdk, hpd⟩
    rcases exists_min_nat P d hpd with ⟨m, hmd, hpm, hmin⟩
    exact ⟨m, Nat.le_trans hmd (Nat.le_of_lt hdk), hpm, hmin⟩
  · refine ⟨k, Nat.le_refl k, hk, ?_⟩
    intro d' hd' hpd'
    exact hlt ⟨d', hd', hpd'⟩
termination_by k

/-- Pigeonhole principle on finite types `Fin m → Fin n` when `n < m`. -/
theorem pigeonhole : ∀ {n m : Nat} (f : Fin m → Fin n), n < m →
    ∃ i j : Fin m, i < j ∧ f i = f j
  | 0, m, f, hm => Fin.elim0 (f ⟨0, hm⟩)
  | n + 1, m, f, hm => by
    have hm1 : m - 1 < m := by omega
    let last : Fin m := ⟨m - 1, hm1⟩
    by_cases hhit : ∃ i : Fin (m - 1), f ⟨i.val, by omega⟩ = f last
    · rcases hhit with ⟨i, hi⟩
      refine ⟨⟨i.val, by omega⟩, last, ?_, hi⟩
      change i.val < m - 1
      exact i.isLt
    · let g : Fin (m - 1) → Fin n := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hlt : y.val < (f last).val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ f last := fun heq => hhit ⟨i, heq⟩
            have hneVal : y.val ≠ (f last).val := fun hv => hne (Fin.ext hv)
            omega⟩
      have hnm : n < m - 1 := by omega
      rcases pigeonhole g hnm with ⟨i, j, hij, hgeq⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
      have hni : f ⟨i.val, by omega⟩ ≠ f last := fun heq => hhit ⟨i, heq⟩
      have hnj : f ⟨j.val, by omega⟩ ≠ f last := fun heq => hhit ⟨j, heq⟩
      have hniVal : (f ⟨i.val, by omega⟩).val ≠ (f last).val := fun hv => hni (Fin.ext hv)
      have hnjVal : (f ⟨j.val, by omega⟩).val ≠ (f last).val := fun hv => hnj (Fin.ext hv)
      have hval := congrArg Fin.val hgeq
      dsimp only [g] at hval
      split at hval <;> split at hval <;> simp only at hval <;> apply Fin.ext <;> omega

/-- Extract an explicit sequence of vertices `f : Fin (k + 1) → Fin n` from `PathOfLen G s v k`. -/
theorem pathOfLen_to_fun {n : Nat} {G : Digraph n} {s v : Fin n} {k : Nat}
    (p : PathOfLen G s v k) :
    ∃ f : Fin (k + 1) → Fin n,
      f ⟨0, Nat.zero_lt_succ k⟩ = s ∧
      f ⟨k, Nat.lt_succ_self k⟩ = v ∧
      ∀ (i : Nat) (hi : i < k), G.adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) = true := by
  induction p with
  | zero =>
    refine ⟨fun _ => s, rfl, rfl, ?_⟩
    intro i hi
    omega
  | @step v w k _ hadj ih =>
    rcases ih with ⟨f, hf0, hfk, hstep⟩
    let f' : Fin (k + 2) → Fin n := fun idx =>
      if h : idx.val ≤ k then f ⟨idx.val, by omega⟩ else w
    refine ⟨f', ?_, ?_, ?_⟩
    · simp only [f', Nat.zero_le, ↓reduceDIte]
      exact hf0
    · simp only [f']
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp [hnot]
    · intro i hi
      by_cases hik : i < k
      · have h1 : i ≤ k := by omega
        have h2 : i + 1 ≤ k := by omega
        simp only [f', h1, h2, ↓reduceDIte]
        exact hstep i hik
      · have heq : i = k := by omega
        subst i
        have h1 : k ≤ k := Nat.le_refl k
        have h2 : ¬ (k + 1 ≤ k) := by omega
        simp only [f', h1, h2, ↓reduceDIte]
        rw [hfk]
        exact hadj

/-- Reconstruct a `PathOfLen` along any contiguous segment `[a, a + len]` of a valid vertex sequence. -/
theorem fun_segment_to_pathOfLen {n : Nat} {G : Digraph n} {k : Nat}
    (f : Fin (k + 1) → Fin n)
    (hstep : ∀ (i : Nat) (hi : i < k), G.adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) = true) :
    ∀ (a len : Nat) (hle : a + len ≤ k),
      PathOfLen G (f ⟨a, by omega⟩) (f ⟨a + len, by omega⟩) len
  | a, 0, _ => .zero
  | a, len + 1, hle =>
    have ih := fun_segment_to_pathOfLen f hstep a len (by omega)
    .step ih (hstep (a + len) (by omega))

/-- Simple-path bound: any reachable vertex is reachable by a path of length strictly less than `n`. -/
theorem pathOfLen_short {n : Nat} {G : Digraph n} {s v : Fin n} (k : Nat)
    (hp : PathOfLen G s v k) : ∃ d < n, PathOfLen G s v d := by
  by_cases hkn : k < n
  · exact ⟨k, hkn, hp⟩
  · rcases pathOfLen_to_fun hp with ⟨f, hf0, hfk, hstep⟩
    have hnm : n < k + 1 := by omega
    rcases pigeonhole f hnm with ⟨i, j, hij, hfij⟩
    have hp1 : PathOfLen G (f ⟨0, by omega⟩) (f ⟨i.val, by omega⟩) i.val := by
      simpa using fun_segment_to_pathOfLen f hstep 0 i.val (by omega)
    have hp2 : PathOfLen G (f ⟨j.val, by omega⟩) (f ⟨k, by omega⟩) (k - j.val) := by
      have hseg := fun_segment_to_pathOfLen f hstep j.val (k - j.val) (by omega)
      have heq : j.val + (k - j.val) = k := by omega
      simpa [heq] using hseg
    rw [hf0] at hp1
    rw [hfk] at hp2
    have hfij' : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := hfij
    rw [hfij'] at hp1
    have hshort := hp1.trans hp2
    have hlt : i.val + (k - j.val) < k := by
      have : i.val < j.val := hij
      omega
    exact pathOfLen_short (i.val + (k - j.val)) hshort
termination_by k

/-- Check whether vertex `w` has an incoming edge from some vertex at BFS distance `k`. -/
def hasPredecessorAt {n : Nat} (G : Digraph n) (dist : Fin n → Option Nat)
    (k : Nat) (w : Fin n) : Bool :=
  (List.finRange n).any (fun v => decide (dist v = some k) && G.adj v w)

theorem hasPredecessorAt_iff {n : Nat} (G : Digraph n) (dist : Fin n → Option Nat)
    (k : Nat) (w : Fin n) :
    hasPredecessorAt G dist k w = true ↔ ∃ v : Fin n, dist v = some k ∧ G.adj v w = true := by
  simp only [hasPredecessorAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, _, h1, h2⟩
    exact ⟨v, h1, h2⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨v, List.mem_finRange v, h1, h2⟩

/-- One layer expansion step of Breadth-First Search (Moore 1959, Lee 1961):
    vertices newly reachable from frontier `L_k` receive distance `k + 1`. -/
def bfsStep {n : Nat} (G : Digraph n) (k : Nat) (dist : Fin n → Option Nat) :
    Fin n → Option Nat :=
  fun w =>
    match dist w with
    | some d => some d
    | none => if hasPredecessorAt G dist k w then some (k + 1) else none

/-- Layered BFS executed for `k` expansion steps from source `s`. -/
def bfsRun {n : Nat} (G : Digraph n) (s : Fin n) : Nat → (Fin n → Option Nat)
  | 0 => fun v => if v = s then some 0 else none
  | k + 1 => bfsStep G k (bfsRun G s k)

/-- Final BFS shortest-path distance table after `n` layers. -/
def bfsDist {n : Nat} (G : Digraph n) (s v : Fin n) : Option Nat :=
  bfsRun G s n v

/-- Core BFS layer invariant: after `k` expansion steps, `bfsRun G s k v = some d`
    if and only if `d ≤ k` and `d` is the exact shortest-path length from `s` to `v`. -/
theorem bfsRun_inv {n : Nat} (G : Digraph n) (s : Fin n) :
    ∀ (k : Nat) (v : Fin n) (d : Nat),
      bfsRun G s k v = some d ↔ d ≤ k ∧ IsShortestDist G s v d := by
  intro k
  induction k with
  | zero =>
    intro v d
    simp only [bfsRun]
    constructor
    · intro h
      split at h
      · rename_i hvs
        subst hvs
        injection h with hd
        subst hd
        refine ⟨Nat.le_refl 0, .zero, ?_⟩
        intro d' hd'
        omega
      · cases h
    · rintro ⟨hd0, hp, _⟩
      have hd : d = 0 := by omega
      subst hd
      cases hp
      simp
  | succ k ih =>
    intro w d
    simp only [bfsRun, bfsStep]
    have hnone_no_path :
        bfsRun G s k w = none → ∀ d' ≤ k, ¬ PathOfLen G s w d' := by
      intro hnone d' hd' hp'
      rcases exists_min_nat (fun len => PathOfLen G s w len) d' hp' with ⟨m, hmd', hpm, hmin⟩
      have hsome : bfsRun G s k w = some m :=
        (ih w m).2 ⟨Nat.le_trans hmd' hd', hpm, hmin⟩
      rw [hnone] at hsome
      cases hsome
    cases hprev : bfsRun G s k w with
    | some d₀ =>
      have ⟨hd0le, hshort0⟩ := (ih w d₀).1 hprev
      constructor
      · intro h
        injection h with heq
        subst heq
        exact ⟨Nat.le_succ_of_le hd0le, hshort0⟩
      · rintro ⟨_, hshort⟩
        have heq : d₀ = d := by
          by_cases hlt : d₀ < d
          · exact absurd hshort0.1 (hshort.2 d₀ hlt)
          · by_cases hgt : d < d₀
            · exact absurd hshort.1 (hshort0.2 d hgt)
            · omega
        rw [heq]
    | none =>
      have hno := hnone_no_path hprev
      constructor
      · intro h
        by_cases hpred : hasPredecessorAt G (bfsRun G s k) k w = true
        · simp only [hpred, ↓reduceIte] at h
          injection h with hd
          subst hd
          rcases (hasPredecessorAt_iff G (bfsRun G s k) k w).1 hpred with ⟨v, hv, hadj⟩
          have ⟨_, hshortv⟩ := (ih v k).1 hv
          refine ⟨Nat.le_refl (k + 1), .step hshortv.1 hadj, ?_⟩
          intro d' hd'
          exact hno d' (by omega)
        · simp only [hpred] at h
          cases h
      · rintro ⟨hdle, hp, hmin⟩
        have hdk : d = k + 1 := by
          by_cases hle : d ≤ k
          · exact absurd hp (hno d hle)
          · omega
        subst hdk
        cases hp with
        | @step v _ _ hpv hadj =>
          have hshortv : IsShortestDist G s v k := by
            refine ⟨hpv, ?_⟩
            intro d' hd' hpv'
            exact hmin (d' + 1) (by omega) (.step hpv' hadj)
          have hv : bfsRun G s k v = some k :=
            (ih v k).2 ⟨Nat.le_refl k, hshortv⟩
          have hpred : hasPredecessorAt G (bfsRun G s k) k w = true :=
            (hasPredecessorAt_iff G (bfsRun G s k) k w).2 ⟨v, hv, hadj⟩
          simp [hpred]

/-- Main Theorem 1 (BFS Unweighted Shortest-Path Optimality):
    `bfsDist G s v = some d` if and only if `d` is the exact shortest-path length from `s` to `v`. -/
theorem bfsDist_eq_some_iff {n : Nat} (G : Digraph n) (s v : Fin n) (d : Nat) :
    bfsDist G s v = some d ↔ PathOfLen G s v d ∧ ∀ d' < d, ¬ PathOfLen G s v d' := by
  unfold bfsDist
  rw [bfsRun_inv]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro hshort
    refine ⟨?_, hshort⟩
    rcases pathOfLen_short d hshort.1 with ⟨d', hd'n, hpd'⟩
    by_cases hlt : d' < d
    · exact absurd hpd' (hshort.2 d' hlt)
    · omega

/-- Main Theorem 2 (BFS Unreachability Characterization):
    `bfsDist G s v = none` if and only if `v` is unreachable from `s` in `G`. -/
theorem bfsDist_eq_none_iff {n : Nat} (G : Digraph n) (s v : Fin n) :
    bfsDist G s v = none ↔ ¬ Reachable G s v := by
  constructor
  · intro hnone ⟨k, hp⟩
    rcases exists_min_nat (fun len => PathOfLen G s v len) k hp with ⟨d, _, hpd, hmin⟩
    have hsome : bfsDist G s v = some d := (bfsDist_eq_some_iff G s v d).2 ⟨hpd, hmin⟩
    rw [hnone] at hsome
    cases hsome
  · intro hunreach
    cases h : bfsDist G s v with
    | none => rfl
    | some d =>
      have ⟨hp, _⟩ := (bfsDist_eq_some_iff G s v d).1 h
      exact absurd ⟨d, hp⟩ hunreach

#print axioms pigeonhole
#print axioms pathOfLen_short
#print axioms bfsRun_inv
#print axioms bfsDist_eq_some_iff
#print axioms bfsDist_eq_none_iff

end Algorithms.BFSShortestPaths
