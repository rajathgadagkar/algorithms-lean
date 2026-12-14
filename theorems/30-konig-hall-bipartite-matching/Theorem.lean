/-
  Theorem 30: Hall's Marriage Theorem & König's Minimax Theorem
  (König 1931, Hall 1935)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `weak_duality`: For any matching `M` and vertex cover `C` of a finite bipartite graph `G`,
     `M.size ≤ C.size`.
  2. `berge_augment`: If a matching `M` admits an alternating path from an unmatched left vertex
     to an unmatched right vertex, then there exists a strictly larger matching `M'` with
     `M'.size = M.size + 1`.
  3. `konig_theorem`: In every finite bipartite graph `G`, there exist a matching `M` and a
     vertex cover `C` with `M.size = C.size` (so max matching size = min vertex cover size),
     proved via the alternating-tree cut construction from a maximum matching.
  4. `hall_marriage_theorem`: `G` has a left-perfect matching covering `Fin m` if and only if
     `∀ S : Fin m → Bool, cardFin S ≤ cardFin (neighborhood G S)`.
-/

namespace Algorithms.KonigHall

/-! ### Finite-Set Cardinality on `Fin k` -/

/-- Count how many indices `i < k` satisfy `P i = true`. -/
def countBelow (k : Nat) (P : Nat → Bool) : Nat :=
  match k with
  | 0 => 0
  | k + 1 => countBelow k P + if P k then 1 else 0

/-- Cardinality of a boolean subset `P : Fin k → Bool`. -/
def cardFin {k : Nat} (P : Fin k → Bool) : Nat :=
  countBelow k (fun i => if h : i < k then P ⟨i, h⟩ else false)

/-- Decidable existential quantifier over `Fin k`. -/
def existsBelow (k : Nat) (P : Nat → Bool) : Bool :=
  match k with
  | 0 => false
  | k + 1 => existsBelow k P || P k

def existsFin (k : Nat) (P : Fin k → Bool) : Bool :=
  existsBelow k (fun i => if h : i < k then P ⟨i, h⟩ else false)

theorem existsBelow_true_iff (k : Nat) (P : Nat → Bool) :
    existsBelow k P = true ↔ ∃ i, i < k ∧ P i = true := by
  induction k with
  | zero => simp [existsBelow]
  | succ k ih =>
    simp only [existsBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hP⟩ | hP)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hP⟩
      · exact ⟨k, Nat.lt_succ_self k, hP⟩
    · rintro ⟨i, hi, hP⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, hP⟩
      · have heq : i = k := by omega
        subst heq
        exact Or.inr hP

theorem existsFin_true_iff {k : Nat} (P : Fin k → Bool) :
    existsFin k P = true ↔ ∃ x : Fin k, P x = true := by
  unfold existsFin
  rw [existsBelow_true_iff]
  constructor
  · rintro ⟨i, hi, hP⟩
    simp only [hi, ↓reduceDIte] at hP
    exact ⟨⟨i, hi⟩, hP⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.val, x.isLt, by simp [x.isLt, hx]⟩

theorem countBelow_le_of_imp (k : Nat) (P Q : Nat → Bool)
    (h : ∀ i, i < k → P i = true → Q i = true) :
    countBelow k P ≤ countBelow k Q := by
  induction k with
  | zero => simp [countBelow]
  | succ k ih =>
    simp only [countBelow]
    have h1 := ih (fun i hi hP => h i (Nat.lt_succ_of_lt hi) hP)
    cases hPk : P k with
    | false => simp; omega
    | true =>
      have hQk := h k (Nat.lt_succ_self k) hPk
      simp [hQk]; omega

theorem cardFin_le_of_imp {k : Nat} {P Q : Fin k → Bool}
    (h : ∀ x : Fin k, P x = true → Q x = true) :
    cardFin P ≤ cardFin Q := by
  apply countBelow_le_of_imp
  intro i hi hP
  simp only [hi, ↓reduceDIte] at hP ⊢
  exact h ⟨i, hi⟩ hP

theorem countBelow_eq_of_eq (k : Nat) (P Q : Nat → Bool)
    (h : ∀ i, i < k → P i = Q i) :
    countBelow k P = countBelow k Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cardFin_eq_of_eq {k : Nat} {P Q : Fin k → Bool}
    (h : ∀ x : Fin k, P x = Q x) :
    cardFin P = cardFin Q := by
  apply countBelow_eq_of_eq
  intro i hi
  simp only [hi, ↓reduceDIte]
  exact h ⟨i, hi⟩

theorem countBelow_le_k (k : Nat) (P : Nat → Bool) :
    countBelow k P ≤ k := by
  induction k with
  | zero => simp [countBelow]
  | succ k ih =>
    simp only [countBelow]
    cases P k <;> simp <;> omega

theorem cardFin_le_n {k : Nat} (P : Fin k → Bool) : cardFin P ≤ k :=
  countBelow_le_k k _

theorem countBelow_add_compl (k : Nat) (P : Nat → Bool) :
    countBelow k P + countBelow k (fun i => !P i) = k := by
  induction k with
  | zero => simp [countBelow]
  | succ k ih =>
    simp only [countBelow]
    by_cases h : P k = true <;> simp [h] <;> omega

theorem cardFin_add_compl {k : Nat} (P : Fin k → Bool) :
    cardFin P + cardFin (fun x => !P x) = k := by
  have h1 : cardFin (fun x => !P x) =
      countBelow k (fun i => !(if h : i < k then P ⟨i, h⟩ else false)) := by
    apply countBelow_eq_of_eq
    intro i hi
    simp [hi]
  rw [h1]
  exact countBelow_add_compl k _

theorem cardFin_split {k : Nat} (P Q : Fin k → Bool) :
    cardFin P = cardFin (fun x => P x && Q x) + cardFin (fun x => P x && !Q x) := by
  suffices aux : ∀ m (p q : Nat → Bool),
      countBelow m p = countBelow m (fun i => p i && q i) + countBelow m (fun i => p i && !q i) by
    unfold cardFin
    have h1 := aux k (fun i => if h : i < k then P ⟨i, h⟩ else false)
                     (fun i => if h : i < k then Q ⟨i, h⟩ else false)
    rw [h1]
    congr 1
    · apply countBelow_eq_of_eq; intro i hi; simp [hi]
    · apply countBelow_eq_of_eq; intro i hi; simp [hi]
  intro m p q
  induction m with
  | zero => simp [countBelow]
  | succ m ih =>
    simp only [countBelow]
    by_cases h1 : p m = true <;> by_cases h2 : q m = true <;> simp [h1, h2] <;> omega

theorem cardFin_eq_n_iff {k : Nat} (P : Fin k → Bool) :
    cardFin P = k ↔ ∀ x : Fin k, P x = true := by
  suffices aux : ∀ m (p : Nat → Bool), countBelow m p = m ↔ ∀ i, i < m → p i = true by
    unfold cardFin
    rw [aux]
    constructor
    · intro h x
      have hx := h x.val x.isLt
      simp only [x.isLt, ↓reduceDIte] at hx
      exact hx
    · intro h i hi
      simp only [hi, ↓reduceDIte]
      exact h ⟨i, hi⟩
  intro m p
  induction m with
  | zero => simp [countBelow]
  | succ m ih =>
    simp only [countBelow]
    have hle := countBelow_le_k m p
    constructor
    · intro heq i hi
      cases hpm : p m with
      | false => simp [hpm] at heq; omega
      | true =>
        simp [hpm] at heq
        by_cases him : i < m
        · exact ih.mp heq i him
        · have : i = m := by omega
          subst this; exact hpm
    · intro hall
      have hm : p m = true := hall m (Nat.lt_succ_self m)
      have hrest : countBelow m p = m := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      simp [hm, hrest]

/-- Removing one true element `y0` from `Q : Fin b → Bool` decreases `cardFin Q` by 1. -/
theorem cardFin_erase {b : Nat} (Q : Fin b → Bool) (y0 : Fin b) (hy0 : Q y0 = true) :
    cardFin (fun y => Q y && decide (y ≠ y0)) + 1 = cardFin Q := by
  suffices aux : ∀ k (q : Nat → Bool),
      (y0.val < k → q y0.val = true →
        countBelow k (fun i => q i && decide (i ≠ y0.val)) + 1 = countBelow k q) ∧
      (k ≤ y0.val →
        countBelow k (fun i => q i && decide (i ≠ y0.val)) = countBelow k q) by
    have hmain := (aux b (fun i => if h : i < b then Q ⟨i, h⟩ else false)).1
      y0.isLt (by simp [y0.isLt, hy0])
    have heq : cardFin (fun y => Q y && decide (y ≠ y0)) =
        countBelow b (fun i => (if h : i < b then Q ⟨i, h⟩ else false) && decide (i ≠ y0.val)) := by
      apply countBelow_eq_of_eq
      intro i hi
      simp only [hi, ↓reduceDIte]
      by_cases h1 : i = y0.val
      · simp [h1]
      · have h2 : (⟨i, hi⟩ : Fin b) ≠ y0 := fun heq => h1 (congrArg Fin.val heq)
        simp [h1, h2]
    rw [heq]
    exact hmain
  intro k q
  induction k with
  | zero =>
    constructor
    · intro hlt; omega
    · intro _; rfl
  | succ k ih =>
    constructor
    · intro hlt hq
      simp only [countBelow]
      by_cases hky : k = y0.val
      · subst hky
        have hle := ih.2 (Nat.le_refl _)
        rw [hle]
        simp [hq]
      · have hlt' : y0.val < k := by omega
        have hrec := ih.1 hlt' hq
        have hdec : decide (k ≠ y0.val) = true := decide_eq_true hky
        simp only [hdec, Bool.and_true]
        omega
    · intro hle
      simp only [countBelow]
      have hne : k ≠ y0.val := by omega
      have hrec := ih.2 (by omega)
      have hdec : decide (k ≠ y0.val) = true := decide_eq_true hne
      rw [hrec]
      simp only [hdec, Bool.and_true]

/-- **Injection Counting Principle:**
    If `f : Fin a → Fin b` maps `P` into `Q` injectively, then `cardFin P ≤ cardFin Q`. -/
theorem cardFin_le_of_inj {a b : Nat} {P : Fin a → Bool} {Q : Fin b → Bool}
    (f : Fin a → Fin b)
    (hmaps : ∀ x, P x = true → Q (f x) = true)
    (hinj : ∀ x y, P x = true → P y = true → f x = f y → x = y) :
    cardFin P ≤ cardFin Q := by
  suffices aux : ∀ k (hk : k ≤ a) (Q' : Fin b → Bool),
      (∀ i (hi : i < k), P ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = true →
        Q' (f ⟨i, Nat.lt_of_lt_of_le hi hk⟩) = true) →
      countBelow k (fun i => if h : i < a then P ⟨i, h⟩ else false) ≤ cardFin Q' by
    exact aux a (Nat.le_refl a) Q (fun i hi hP => hmaps ⟨i, hi⟩ hP)
  intro k
  induction k with
  | zero =>
    intro _ _ _
    simp [countBelow]
  | succ k ih =>
    intro hk Q' hQ'
    have hka : k < a := Nat.lt_of_succ_le hk
    simp only [countBelow, hka, ↓reduceDIte]
    cases hPk : P ⟨k, hka⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (Nat.le_of_lt hka) Q' (fun i hi hP => hQ' i (Nat.lt_succ_of_lt hi) hP)
    | true =>
      simp only [↓reduceIte]
      let y0 := f ⟨k, hka⟩
      have hy0 : Q' y0 = true := hQ' k (Nat.lt_succ_self k) hPk
      let Q'' : Fin b → Bool := fun y => Q' y && decide (y ≠ y0)
      have hrec := ih (Nat.le_of_lt hka) Q'' (by
        intro i hi hPi
        have hQi : Q' (f ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_of_lt hka)⟩) = true :=
          hQ' i (Nat.lt_succ_of_lt hi) hPi
        have hne : f ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_of_lt hka)⟩ ≠ y0 := by
          intro heq
          have hfin := hinj ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_of_lt hka)⟩ ⟨k, hka⟩ hPi hPk heq
          have : i = k := congrArg Fin.val hfin
          omega
        simp [Q'', hQi, hne])
      have herase : cardFin Q'' + 1 = cardFin Q' := cardFin_erase Q' y0 hy0
      omega

/-! ### Bipartite Graphs, Matchings, Vertex Covers, and Neighborhoods -/

/-- A finite bipartite graph with left part `Fin m` and right part `Fin n`. -/
structure BipartiteGraph (m n : Nat) where
  adj : Fin m → Fin n → Bool

/-- A matching in `G`, represented as a partial injection `mateL : Fin m → Option (Fin n)`. -/
structure Matching {m n : Nat} (G : BipartiteGraph m n) where
  mateL : Fin m → Option (Fin n)
  valid : ∀ u v, mateL u = some v → G.adj u v = true
  inj : ∀ u1 u2 v, mateL u1 = some v → mateL u2 = some v → u1 = u2

/-- Number of matched edges in `M`. -/
def Matching.size {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) : Nat :=
  cardFin (fun u => (M.mateL u).isSome)

/-- `M` covers all left vertices `Fin m`. -/
def Matching.CoversLeft {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) : Prop :=
  ∀ u : Fin m, (M.mateL u).isSome = true

/-- Right vertex `v` is unmatched in `M`. -/
def Matching.UnmatchedR {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) (v : Fin n) : Prop :=
  ∀ u : Fin m, M.mateL u ≠ some v

/-- The empty matching. -/
def emptyMatching {m n : Nat} (G : BipartiteGraph m n) : Matching G where
  mateL _ := none
  valid _ _ h := by cases h
  inj _ _ _ h := by cases h

/-- A vertex cover `(L, R)` of `G`: every edge has an endpoint in `L` or `R`. -/
structure VertexCover {m n : Nat} (G : BipartiteGraph m n) where
  L : Fin m → Bool
  R : Fin n → Bool
  covers : ∀ u v, G.adj u v = true → L u = true ∨ R v = true

/-- Total size `|L| + |R|` of a vertex cover. -/
def VertexCover.size {m n : Nat} {G : BipartiteGraph m n} (C : VertexCover G) : Nat :=
  cardFin C.L + cardFin C.R

/-- Neighborhood `N(S)` of a left subset `S : Fin m → Bool`. -/
def neighborhood {m n : Nat} (G : BipartiteGraph m n) (S : Fin m → Bool) : Fin n → Bool :=
  fun v => existsFin m (fun u => S u && G.adj u v)

theorem neighborhood_true_iff {m n : Nat} (G : BipartiteGraph m n) (S : Fin m → Bool) (v : Fin n) :
    neighborhood G S v = true ↔ ∃ u : Fin m, S u = true ∧ G.adj u v = true := by
  unfold neighborhood
  rw [existsFin_true_iff]
  simp [Bool.and_eq_true]

/-! ### Part 1: Weak Duality (`|M| ≤ |C|`) -/

/-- **Theorem 1 (Weak Duality):**
    For every matching `M` and every vertex cover `C`, `M.size ≤ C.size`. -/
theorem weak_duality {m n : Nat} {G : BipartiteGraph m n}
    (M : Matching G) (C : VertexCover G) : M.size ≤ C.size := by
  unfold Matching.size VertexCover.size
  rw [cardFin_split (fun u => (M.mateL u).isSome) C.L]
  have hL : cardFin (fun u => (M.mateL u).isSome && C.L u) ≤ cardFin C.L :=
    cardFin_le_of_imp (fun u h => by simp [Bool.and_eq_true] at h; exact h.2)
  have hR : cardFin (fun u => (M.mateL u).isSome && !C.L u) ≤ cardFin C.R := by
    by_cases hn : n = 0
    · subst hn
      have h0 : cardFin (fun u => (M.mateL u).isSome && !C.L u) = 0 := by
        have hle : cardFin (fun u => (M.mateL u).isSome && !C.L u) ≤
            cardFin (fun _ : Fin m => false) := by
          apply cardFin_le_of_imp
          intro u hu
          simp [Bool.and_eq_true] at hu
          cases hm : M.mateL u with
          | none => simp [hm] at hu
          | some v => exact Fin.elim0 v
        have hfalse : cardFin (fun _ : Fin m => false) = 0 := by
          have := cardFin_add_compl (fun _ : Fin m => false)
          have htrue : cardFin (fun _ : Fin m => !false) = m :=
            (cardFin_eq_n_iff _).mpr (fun _ => rfl)
          omega
        omega
      omega
    · let v0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let f : Fin m → Fin n := fun u => (M.mateL u).getD v0
      apply cardFin_le_of_inj f
      · intro u hu
        simp [Bool.and_eq_true] at hu
        cases hm : M.mateL u with
        | none => simp [hm] at hu
        | some v =>
          have hfv : f u = v := by simp [f, hm]
          rw [hfv]
          have hadj : G.adj u v = true := M.valid u v hm
          rcases C.covers u v hadj with hLu | hRv
          · simp [hLu] at hu
          · exact hRv
      · intro u1 u2 h1 h2 heq
        simp [Bool.and_eq_true] at h1 h2
        cases hm1 : M.mateL u1 with
        | none => simp [hm1] at h1
        | some v1 =>
          cases hm2 : M.mateL u2 with
          | none => simp [hm2] at h2
          | some v2 =>
            have hf1 : f u1 = v1 := by simp [f, hm1]
            have hf2 : f u2 = v2 := by simp [f, hm2]
            rw [hf1, hf2] at heq
            subst heq
            exact M.inj u1 u2 v1 hm1 hm2
  omega

/-! ### Part 2: Alternating Paths & Berge's Augmenting Path Theorem -/

/-- Left vertex `u` is reachable from an unmatched left vertex via an alternating path
    of `k` matched-edge steps (`M`-alternating path of length `2k`). -/
inductive AltReachLK {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) :
    Nat → Fin m → Prop where
  | zero (u : Fin m) : M.mateL u = none → AltReachLK M 0 u
  | succ {k : Nat} {u u' : Fin m} {v : Fin n} :
      AltReachLK M k u → G.adj u v = true → M.mateL u' = some v → AltReachLK M (k + 1) u'

/-- Left vertex `u` is reachable from some unmatched left vertex via an alternating path. -/
def AltReachL {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) (u : Fin m) : Prop :=
  ∃ k, AltReachLK M k u

/-- Right vertex `v` is reachable from some unmatched left vertex via an alternating path. -/
def AltReachR {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) (v : Fin n) : Prop :=
  ∃ u, AltReachL M u ∧ G.adj u v = true

/-- **Theorem 2 (Berge's Augmenting Path Lemma):**
    If an alternating path reaches an unmatched right vertex, then `M` can be augmented
    to a matching `M'` with `M'.size = M.size + 1`. -/
theorem berge_augment_aux {m n : Nat} {G : BipartiteGraph m n} (k : Nat) :
    ∀ (M : Matching G),
      (∃ j ≤ k, ∃ u v, AltReachLK M j u ∧ G.adj u v = true ∧ M.UnmatchedR v) →
      ∃ M' : Matching G, M'.size = M.size + 1 := by
  induction k with
  | zero =>
    rintro M ⟨j, hj0, u, v, halt, hadj, hunm⟩
    have hj : j = 0 := Nat.eq_zero_of_le_zero hj0
    subst hj
    cases halt with
    | zero _ hnone =>
      let M' : Matching G := {
        mateL := fun x => if x = u then some v else M.mateL x
        valid := by
          intro x y hxy
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte] at hxy; injection hxy with hy; subst hy; exact hadj
          · simp only [hxu, ↓reduceIte] at hxy; exact M.valid x y hxy
        inj := by
          intro x1 x2 y h1 h2
          by_cases hx1 : x1 = u <;> by_cases hx2 : x2 = u
          · exact hx1.trans hx2.symm
          · subst hx1
            simp only [↓reduceIte] at h1
            simp only [hx2, ↓reduceIte] at h2
            injection h1 with hy; subst hy
            exact False.elim (hunm x2 h2)
          · subst hx2
            simp only [hx1, ↓reduceIte] at h1
            simp only [↓reduceIte] at h2
            injection h2 with hy; subst hy
            exact False.elim (hunm x1 h1)
          · simp only [hx1, hx2, ↓reduceIte] at h1 h2
            exact M.inj x1 x2 y h1 h2
      }
      refine ⟨M', ?_⟩
      have herase := cardFin_erase (fun x => (M'.mateL x).isSome) u (by simp [M'])
      have hsame : cardFin (fun x => (M'.mateL x).isSome && decide (x ≠ u)) = M.size := by
        apply cardFin_eq_of_eq
        intro x
        by_cases hxu : x = u
        · subst hxu; simp [M', hnone]
        · simp [M', hxu]
      unfold Matching.size
      rw [← herase, hsame]
      rfl
  | succ k ih =>
    intro M hex
    by_cases hearlier : ∃ j ≤ k, ∃ u v, AltReachLK M j u ∧ G.adj u v = true ∧ M.UnmatchedR v
    · exact ih M hearlier
    · rcases hex with ⟨j, hjk, u, v, halt, hadj, hunm⟩
      have hjeq : j = k + 1 := by
        by_cases hle : j ≤ k
        · exact False.elim (hearlier ⟨j, hle, u, v, halt, hadj, hunm⟩)
        · omega
      subst hjeq
      cases halt with
      | @succ _ u_prev _ v_mid hprev hadj_prev hmate_u =>
        have hvne : v_mid ≠ v := fun heq => hunm u (heq ▸ hmate_u)
        let M1 : Matching G := {
          mateL := fun x => if x = u then some v else M.mateL x
          valid := by
            intro x y hxy
            by_cases hxu : x = u
            · subst hxu; simp only [↓reduceIte] at hxy; injection hxy with hy; subst hy; exact hadj
            · simp only [hxu, ↓reduceIte] at hxy; exact M.valid x y hxy
          inj := by
            intro x1 x2 y h1 h2
            by_cases hx1 : x1 = u <;> by_cases hx2 : x2 = u
            · exact hx1.trans hx2.symm
            · subst hx1
              simp only [↓reduceIte] at h1
              simp only [hx2, ↓reduceIte] at h2
              injection h1 with hy; subst hy
              exact False.elim (hunm x2 h2)
            · subst hx2
              simp only [hx1, ↓reduceIte] at h1
              simp only [↓reduceIte] at h2
              injection h2 with hy; subst hy
              exact False.elim (hunm x1 h1)
            · simp only [hx1, hx2, ↓reduceIte] at h1 h2
              exact M.inj x1 x2 y h1 h2
        }
        have hM1_size : M1.size = M.size := by
          apply cardFin_eq_of_eq
          intro x
          by_cases hxu : x = u
          · subst hxu; simp [M1, hmate_u]
          · simp [M1, hxu]
        have hM1_unm : M1.UnmatchedR v_mid := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu
            simp only [M1, ↓reduceIte] at hx
            injection hx with hvv
            exact hvne hvv.symm
          · simp only [M1, hxu, ↓reduceIte] at hx
            exact hxu (M.inj x u v_mid hx hmate_u)
        have hM1_alt : ∀ r ≤ k, ∀ w, AltReachLK M r w → AltReachLK M1 r w := by
          intro r hr w hw
          induction hw with
          | zero a hnone =>
            have hau : a ≠ u := by
              intro heq; subst heq; rw [hmate_u] at hnone; cases hnone
            exact AltReachLK.zero a (by simp [M1, hau, hnone])
          | @succ r' a b y hpa hab hmb ihw =>
            have hbu : b ≠ u := by
              intro heq
              subst heq
              exact hearlier ⟨r' + 1, hr, b, v, AltReachLK.succ hpa hab hmb, hadj, hunm⟩
            exact AltReachLK.succ (ihw (by omega)) hab (by simp [M1, hbu, hmb])
        have hprev1 : AltReachLK M1 k u_prev := hM1_alt k (Nat.le_refl k) u_prev hprev
        rcases ih M1 ⟨k, Nat.le_refl k, u_prev, v_mid, hprev1, hadj_prev, hM1_unm⟩ with ⟨M', hM'⟩
        exact ⟨M', by rw [hM', hM1_size]⟩

theorem berge_augment {m n : Nat} {G : BipartiteGraph m n} {M : Matching G} {v : Fin n}
    (hreach : AltReachR M v) (hunm : M.UnmatchedR v) :
    ∃ M' : Matching G, M'.size = M.size + 1 := by
  rcases hreach with ⟨u, ⟨k, hk⟩, hadj⟩
  exact berge_augment_aux k M ⟨k, Nat.le_refl k, u, v, hk, hadj, hunm⟩

/-! ### Part 3: König's Minimax Theorem (`max |M| = min |C|`) -/

/-- Every bipartite graph on `Fin m × Fin n` has a maximum-size matching. -/
theorem exists_max_matching {m n : Nat} (G : BipartiteGraph m n) :
    ∃ M : Matching G, ∀ M' : Matching G, M'.size ≤ M.size := by
  suffices aux : ∀ b, (∀ M : Matching G, M.size ≤ b) →
      ∃ M : Matching G, ∀ M' : Matching G, M'.size ≤ M.size by
    exact aux m (fun M => cardFin_le_n _)
  intro b
  induction b with
  | zero =>
    intro hle
    refine ⟨emptyMatching G, ?_⟩
    intro M'
    have := hle M'
    omega
  | succ b ih =>
    intro hle
    by_cases hex : ∃ M : Matching G, M.size = b + 1
    · rcases hex with ⟨M, hM⟩
      exact ⟨M, fun M' => by rw [hM]; exact hle M'⟩
    · apply ih
      intro M
      have h1 := hle M
      by_cases heq : M.size = b + 1
      · exact False.elim (hex ⟨M, heq⟩)
      · omega

/-- König's alternating-tree vertex cover built from a matching `M`:
    `L = { u | ¬ AltReachL M u }`, `R = { v | AltReachR M v }`. -/
noncomputable def konigCover {m n : Nat} {G : BipartiteGraph m n} (M : Matching G) :
    VertexCover G where
  L u := !@decide (AltReachL M u) (Classical.propDecidable _)
  R v := @decide (AltReachR M v) (Classical.propDecidable _)
  covers := by
    intro u v hadj
    by_cases hu : AltReachL M u
    · right
      have hv : AltReachR M v := ⟨u, hu, hadj⟩
      simp [hv]
    · left
      simp [hu]

/-- **Theorem 3 (König's Minimax Theorem, 1931):**
    Every finite bipartite graph `G` admits a matching `M` and a vertex cover `C`
    with `M.size = C.size`. -/
theorem konig_theorem {m n : Nat} (G : BipartiteGraph m n) :
    ∃ (M : Matching G) (C : VertexCover G), M.size = C.size := by
  rcases exists_max_matching G with ⟨M, hmax⟩
  let C := konigCover M
  refine ⟨M, C, ?_⟩
  have hle1 : M.size ≤ C.size := weak_duality M C
  have hno_unm : ∀ v : Fin n, AltReachR M v → ∃ u : Fin m, M.mateL u = some v := by
    intro v hv
    by_cases hex : ∃ u : Fin m, M.mateL u = some v
    · exact hex
    · have hunm : M.UnmatchedR v := fun u hu => hex ⟨u, hu⟩
      rcases berge_augment hv hunm with ⟨M', hM'⟩
      have hle := hmax M'
      omega
  have hL_matched : ∀ u : Fin m, C.L u = true → (M.mateL u).isSome = true := by
    intro u hLu
    cases hm : M.mateL u with
    | some _ => rfl
    | none =>
      have halt : AltReachL M u := ⟨0, AltReachLK.zero u hm⟩
      simp [C, konigCover, halt] at hLu
  have hL_eq : cardFin C.L = cardFin (fun u => (M.mateL u).isSome && C.L u) := by
    apply cardFin_eq_of_eq
    intro u
    cases hLu : C.L u with
    | false => simp
    | true => simp [hL_matched u hLu]
  have hR_le : cardFin C.R ≤ cardFin (fun u => (M.mateL u).isSome && !C.L u) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hR0 : ∀ v : Fin n, C.R v = false := by
        intro v
        by_cases hv : AltReachR M v
        · rcases hv with ⟨u, _, _⟩
          exact Fin.elim0 u
        · simp [C, konigCover, hv]
      have hcard0 : cardFin C.R = 0 := by
        have h1 := cardFin_add_compl C.R
        have h2 : cardFin (fun v => !C.R v) = n :=
          (cardFin_eq_n_iff _).mpr (fun v => by simp [hR0 v])
        omega
      omega
    · let u0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      let f : Fin n → Fin m := fun v =>
        @dite _ (AltReachR M v) (Classical.propDecidable _)
          (fun hv => Classical.choose (hno_unm v hv)) (fun _ => u0)
      apply cardFin_le_of_inj f
      · intro v hRv
        have hv : AltReachR M v := by
          simp only [C, konigCover, decide_eq_true_eq] at hRv
          exact hRv
        have hfu : M.mateL (f v) = some v := by
          simp only [f, hv, ↓reduceDIte]
          exact Classical.choose_spec (hno_unm v hv)
        have halt_fu : AltReachL M (f v) := by
          rcases hv with ⟨u, ⟨k, hk⟩, hadj⟩
          exact ⟨k + 1, AltReachLK.succ hk hadj hfu⟩
        simp [C, konigCover, hfu, halt_fu]
      · intro v1 v2 h1 h2 heq
        have hv1 : AltReachR M v1 := by
          simp only [C, konigCover, decide_eq_true_eq] at h1; exact h1
        have hv2 : AltReachR M v2 := by
          simp only [C, konigCover, decide_eq_true_eq] at h2; exact h2
        have hm1 : M.mateL (f v1) = some v1 := by
          simp only [f, hv1, ↓reduceDIte]; exact Classical.choose_spec (hno_unm v1 hv1)
        have hm2 : M.mateL (f v2) = some v2 := by
          simp only [f, hv2, ↓reduceDIte]; exact Classical.choose_spec (hno_unm v2 hv2)
        rw [heq, hm2] at hm1
        injection hm1 with hvv
        exact hvv.symm
  have hMsplit : M.size =
      cardFin (fun u => (M.mateL u).isSome && C.L u) +
      cardFin (fun u => (M.mateL u).isSome && !C.L u) :=
    cardFin_split (fun u => (M.mateL u).isSome) C.L
  have hle2 : C.size ≤ M.size := by
    unfold VertexCover.size
    omega
  exact Nat.le_antisymm hle1 hle2

/-! ### Part 4: Hall's Marriage Theorem -/

/-- Hall's condition: every left subset `S` has at least `|S|` neighbors on the right. -/
def HallCondition {m n : Nat} (G : BipartiteGraph m n) : Prop :=
  ∀ S : Fin m → Bool, cardFin S ≤ cardFin (neighborhood G S)

/-- **Theorem 4 (Hall's Marriage Theorem, 1935):**
    A finite bipartite graph `G` has a matching covering `Fin m` if and only if
    Hall's condition holds. -/
theorem hall_marriage_theorem {m n : Nat} (G : BipartiteGraph m n) :
    (∃ M : Matching G, M.CoversLeft) ↔ HallCondition G := by
  constructor
  · rintro ⟨M, hcov⟩ S
    by_cases hn : n = 0
    · subst hn
      have hS0 : ∀ u : Fin m, S u = false := by
        intro u
        have hu := hcov u
        cases hm : M.mateL u with
        | none => simp [hm] at hu
        | some v => exact Fin.elim0 v
      have hcard0 : cardFin S = 0 := by
        have h1 := cardFin_add_compl S
        have h2 : cardFin (fun u => !S u) = m :=
          (cardFin_eq_n_iff _).mpr (fun u => by simp [hS0 u])
        omega
      omega
    · let v0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let f : Fin m → Fin n := fun u => (M.mateL u).getD v0
      apply cardFin_le_of_inj f
      · intro u hSu
        have hu := hcov u
        cases hm : M.mateL u with
        | none => simp [hm] at hu
        | some v =>
          have hfv : f u = v := by simp [f, hm]
          rw [hfv]
          exact (neighborhood_true_iff G S v).mpr ⟨u, hSu, M.valid u v hm⟩
      · intro u1 u2 _ _ heq
        have h1 := hcov u1
        have h2 := hcov u2
        cases hm1 : M.mateL u1 with
        | none => simp [hm1] at h1
        | some v1 =>
          cases hm2 : M.mateL u2 with
          | none => simp [hm2] at h2
          | some v2 =>
            have hf1 : f u1 = v1 := by simp [f, hm1]
            have hf2 : f u2 = v2 := by simp [f, hm2]
            rw [hf1, hf2] at heq
            subst heq
            exact M.inj u1 u2 v1 hm1 hm2
  · intro hhall
    rcases konig_theorem G with ⟨M, C, hMC⟩
    let S : Fin m → Bool := fun u => !C.L u
    have hNS_le_R : cardFin (neighborhood G S) ≤ cardFin C.R := by
      apply cardFin_le_of_imp
      intro v hv
      rcases (neighborhood_true_iff G S v).mp hv with ⟨u, hSu, hadj⟩
      rcases C.covers u v hadj with hLu | hRv
      · simp [S, hLu] at hSu
      · exact hRv
    have hS_le_R : cardFin S ≤ cardFin C.R := Nat.le_trans (hhall S) hNS_le_R
    have hcompl : cardFin C.L + cardFin S = m := cardFin_add_compl C.L
    have hM_le : M.size ≤ m := cardFin_le_n _
    have hM_eq : M.size = m := by
      unfold VertexCover.size at hMC
      omega
    exact ⟨M, (cardFin_eq_n_iff (fun u => (M.mateL u).isSome)).mp hM_eq⟩

end Algorithms.KonigHall

#print axioms Algorithms.KonigHall.weak_duality
#print axioms Algorithms.KonigHall.berge_augment
#print axioms Algorithms.KonigHall.konig_theorem
#print axioms Algorithms.KonigHall.hall_marriage_theorem
