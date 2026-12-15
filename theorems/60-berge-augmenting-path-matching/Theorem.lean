/-
  Theorem 60: Berge's Augmenting Path Theorem for Maximum Matching
  (Berge 1957)

  Formalizes finite undirected simple graphs on `Fin n`, matchings as loopless
  partial involutions (vertex-disjoint edge sets), matching cardinality,
  `M`-alternating and `M`-augmenting paths, symmetric difference augmentation
  `augment M P`, and Berge's Theorem:
  1. `augment_valid_and_size`: Flipping along an `M`-augmenting path `P` yields
     a valid matching of size `|M| + 1`.
  2. `exists_augmenting_path_of_lt`: If `|M| < |M'|`, there exists an
     `M`-augmenting path in `G` (constructed from `M ⊕ M'`).
  3. `berge_theorem`: `M` is a maximum-cardinality matching in `G` iff `G`
     admits no `M`-augmenting path.

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.BergeAugmentingPathMatching

/-- A finite undirected simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/--
  A matching `M` in `G`: a partial involution `mate : Fin n → Option (Fin n)`
  whose matched pairs are edges of `G`. Vertex-disjointness is guaranteed by
  functionality of `mate`.
-/
structure Matching {n : Nat} (G : SimpleGraph n) where
  mate : Fin n → Option (Fin n)
  adj_of_mate : ∀ u v, mate u = some v → G.adj u v
  symm_of_mate : ∀ u v, mate u = some v → mate v = some u

namespace Matching

/-- Edge membership in a matching. -/
def hasEdge {n : Nat} {G : SimpleGraph n} (M : Matching G) (u v : Fin n) : Prop :=
  M.mate u = some v

/-- A vertex is `M`-exposed (unmatched) if `M.mate v = none`. -/
def exposed {n : Nat} {G : SimpleGraph n} (M : Matching G) (v : Fin n) : Prop :=
  M.mate v = none

/-- A vertex is `M`-matched if `M.mate v` is `some _`. -/
def matched {n : Nat} {G : SimpleGraph n} (M : Matching G) (v : Fin n) : Prop :=
  (M.mate v).isSome = true

theorem ne_of_mate {n : Nat} {G : SimpleGraph n} (M : Matching G) {u v : Fin n}
    (h : M.mate u = some v) : u ≠ v := by
  intro heq
  subst heq
  exact G.loopless u (M.adj_of_mate u u h)

theorem mate_inj {n : Nat} {G : SimpleGraph n} (M : Matching G) {u₁ u₂ v : Fin n}
    (h₁ : M.mate u₁ = some v) (h₂ : M.mate u₂ = some v) : u₁ = u₂ := by
  have hs₁ := M.symm_of_mate u₁ v h₁
  have hs₂ := M.symm_of_mate u₂ v h₂
  rw [hs₁] at hs₂
  exact Option.some.inj hs₂

/-- Number of matched vertices in `M`. -/
def matchedCount {n : Nat} {G : SimpleGraph n} (M : Matching G) : Nat :=
  (List.finRange n).countP (fun v => (M.mate v).isSome)

/-- Cardinality `|M|` (number of undirected edges `{u, v}` counted once via `u < v`). -/
def size {n : Nat} {G : SimpleGraph n} (M : Matching G) : Nat :=
  (List.finRange n).countP (fun u =>
    match M.mate u with
    | some v => decide (u.val < v.val)
    | none => false)

end Matching

/-! ### Finite Counting & Injection Helpers on `Fin n` -/

private theorem countP_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length := by
  intro L₁
  induction L₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro L₂ hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
    have ha₂ : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    rcases List.append_of_mem ha₂ with ⟨A, B, rfl⟩
    have hsub' : ∀ x, x ∈ rest → x ∈ A ++ B := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      have hx₂ : x ∈ A ++ a :: B := hsub x (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hx₂ with hA | hB
      · exact List.mem_append_left _ hA
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact False.elim (hne rfl)
        · exact List.mem_append_right _ hB'
    have hle := ih (A ++ B) hnd_rest hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

private theorem nodup_fin_length_le {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) :
    L.length ≤ n := by
  have h := countP_le_of_nodup_subset L (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using h

private theorem countP_eq_filter_length {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p a <;> simp [ih]

/-- If `f` maps `{x | p x}` injectively into `{y | q y}`, then `countP p ≤ countP q`. -/
private theorem countP_le_of_inj {n : Nat} (p q : Fin n → Bool) (f : Fin n → Fin n)
    (hmaps : ∀ x, p x = true → q (f x) = true)
    (hinj : ∀ x y, p x = true → p y = true → f x = f y → x = y) :
    (List.finRange n).countP p ≤ (List.finRange n).countP q := by
  rw [countP_eq_filter_length, countP_eq_filter_length]
  let A := (List.finRange n).filter p
  let B := (List.finRange n).filter q
  have hndA : A.Nodup := (List.nodup_finRange n).filter p
  have hnd_map : (A.map f).Nodup := by
    have : ∀ L : List (Fin n), L.Nodup → (∀ x, x ∈ L → p x = true) → (L.map f).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hp
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
        refine List.nodup_cons.mpr ⟨?_, ih hnd_rest (fun x hx => hp x (List.mem_cons_of_mem a hx))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb_rest, hfb⟩
        have hab : b = a := hinj b a
          (hp b (List.mem_cons_of_mem a hb_rest))
          (hp a (List.mem_cons_self ..)) hfb
        exact ha_not (hab ▸ hb_rest)
    exact this A hndA (fun x hx => (List.mem_filter.mp hx).2)
  have hsub : ∀ y, y ∈ A.map f → y ∈ B := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hxA, rfl⟩
    have hpx : p x = true := (List.mem_filter.mp hxA).2
    exact List.mem_filter.mpr ⟨List.mem_finRange (f x), hmaps x hpx⟩
  have hle := countP_le_of_nodup_subset (A.map f) B hnd_map hsub
  simpa [List.length_map] using hle

private theorem countP_add_disjoint {α : Type} (p q r : α → Bool) (L : List α)
    (hpart : ∀ x, r x = true ↔ (p x = true ∨ q x = true))
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    L.countP r = L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, ih]
    have hp := hpart a
    have hd := hdisj a
    cases hpa : p a <;> cases hqa : q a <;> cases hra : r a <;> simp_all <;> omega

/-- Fundamental handshaking identity for matchings: `matchedCount M = 2 * size M`. -/
theorem Matching.matchedCount_eq_two_mul_size {n : Nat} {G : SimpleGraph n} (M : Matching G) :
    M.matchedCount = 2 * M.size := by
  let pLt : Fin n → Bool := fun u =>
    match M.mate u with | some v => decide (u.val < v.val) | none => false
  let pGt : Fin n → Bool := fun u =>
    match M.mate u with | some v => decide (v.val < u.val) | none => false
  have hsum : M.matchedCount = (List.finRange n).countP pLt + (List.finRange n).countP pGt := by
    refine countP_add_disjoint pLt pGt (fun v => (M.mate v).isSome) (List.finRange n) ?_ ?_
    · intro u
      cases hm : M.mate u with
      | none => simp [pLt, pGt, hm]
      | some v =>
        have hne : u.val ≠ v.val := fun h => M.ne_of_mate hm (Fin.ext h)
        simp only [Option.isSome_some, pLt, pGt, hm, decide_eq_true_eq, true_iff]
        omega
    · intro u ⟨h1, h2⟩
      cases hm : M.mate u with
      | none => simp [pLt, hm] at h1
      | some v =>
        simp only [pLt, pGt, hm, decide_eq_true_eq] at h1 h2
        omega
  -- `M.mate` bijects `pLt` with `pGt`
  let f : Fin n → Fin n := fun u => (M.mate u).getD u
  have hle1 : (List.finRange n).countP pLt ≤ (List.finRange n).countP pGt := by
    refine countP_le_of_inj pLt pGt f ?_ ?_
    · intro u hu
      cases hm : M.mate u with
      | none => simp [pLt, hm] at hu
      | some v =>
        simp only [pLt, hm, decide_eq_true_eq] at hu
        have hsym := M.symm_of_mate u v hm
        simp [f, hm, pGt, hsym, hu]
    · intro x y hx hy hfx
      cases hmx : M.mate x with
      | none => simp [pLt, hmx] at hx
      | some vx =>
        cases hmy : M.mate y with
        | none => simp [pLt, hmy] at hy
        | some vy =>
          simp only [f, hmx, hmy, Option.getD_some] at hfx
          subst hfx
          exact M.mate_inj hmx hmy
  have hle2 : (List.finRange n).countP pGt ≤ (List.finRange n).countP pLt := by
    refine countP_le_of_inj pGt pLt f ?_ ?_
    · intro u hu
      cases hm : M.mate u with
      | none => simp [pGt, hm] at hu
      | some v =>
        simp only [pGt, hm, decide_eq_true_eq] at hu
        have hsym := M.symm_of_mate u v hm
        simp [f, hm, pLt, hsym, hu]
    · intro x y hx hy hfx
      cases hmx : M.mate x with
      | none => simp [pGt, hmx] at hx
      | some vx =>
        cases hmy : M.mate y with
        | none => simp [pGt, hmy] at hy
        | some vy =>
          simp only [f, hmx, hmy, Option.getD_some] at hfx
          subst hfx
          exact M.mate_inj hmx hmy
  have heq : (List.finRange n).countP pLt = (List.finRange n).countP pGt :=
    Nat.le_antisymm hle1 hle2
  have hsize : M.size = (List.finRange n).countP pLt := rfl
  omega

/-! ### M-Alternating and M-Augmenting Paths, and Augmentation -/

/--
  An `M`-augmenting path represented as a non-empty list of pairs
  `[(a₀, b₀), (a₁, b₁), ..., (a_k, b_k)]` where:
  - `(a_i, b_i)` are non-matching edges in `G` (`G.adj a_i b_i`),
  - `(b_i, a_{i+1})` are matching edges in `M` (`M.mate b_i = some a_{i+1}`),
  - `a₀` and `b_k` are `M`-exposed (`M.mate a₀ = none` and `M.mate b_k = none`),
  - all `2k + 2` vertices are pairwise distinct (`Nodup`).
-/
def pairsToVerts {n : Nat} : List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | (a, b) :: rest => a :: b :: pairsToVerts rest

/-- Alternating condition on pairs starting after the first exposed vertex. -/
def IsAugChain {n : Nat} (G : SimpleGraph n) (M : Matching G) :
    List (Fin n × Fin n) → Prop
  | [] => False
  | [(a, b)] => G.adj a b ∧ M.mate b = none
  | (a, b) :: (c, d) :: rest =>
      G.adj a b ∧ M.mate b = some c ∧ IsAugChain G M ((c, d) :: rest)

/-- `P` is an `M`-augmenting path in `G`. -/
def IsAugmentingPath {n : Nat} (G : SimpleGraph n) (M : Matching G)
    (P : List (Fin n × Fin n)) : Prop :=
  (pairsToVerts P).Nodup ∧
  match P with
  | [] => False
  | (a, _) :: _ => M.mate a = none ∧ IsAugChain G M P

/-- Look up the new partner of vertex `x` along the pair list `P`. -/
def pairLookup {n : Nat} : List (Fin n × Fin n) → Fin n → Option (Fin n)
  | [], _ => none
  | (a, b) :: rest, x =>
    if x = a then some b
    else if x = b then some a
    else pairLookup rest x

theorem pairLookup_none_iff {n : Nat} :
    ∀ (P : List (Fin n × Fin n)) (x : Fin n),
      pairLookup P x = none ↔ x ∉ pairsToVerts P
  | [], _ => by simp [pairLookup, pairsToVerts]
  | (a, b) :: rest, x => by
    simp only [pairLookup, pairsToVerts, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb, pairLookup_none_iff rest x]

theorem pairLookup_isSome_iff {n : Nat} (P : List (Fin n × Fin n)) (x : Fin n) :
    (pairLookup P x).isSome = true ↔ x ∈ pairsToVerts P := by
  cases h : pairLookup P x with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact (pairLookup_none_iff P x).mp h
  | some y =>
    simp only [Option.isSome_some, true_iff]
    exact Classical.byContradiction fun hnot => by
      have hn := (pairLookup_none_iff P x).mpr hnot
      rw [h] at hn
      cases hn

private theorem pairLookup_symm {n : Nat} :
    ∀ (P : List (Fin n × Fin n)), (pairsToVerts P).Nodup →
      ∀ u v, pairLookup P u = some v → pairLookup P v = some u
  | [], _, _, _, h => by simp [pairLookup] at h
  | (a, b) :: rest, hnd, u, v, h => by
    simp only [pairsToVerts] at hnd
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_b⟩
    rcases List.nodup_cons.mp hnd_b with ⟨hb_not, hnd_rest⟩
    have hab_ne : a ≠ b := fun heq => ha_not (heq ▸ List.mem_cons_self ..)
    have ha_not_rest : a ∉ pairsToVerts rest := fun hm => ha_not (List.mem_cons_of_mem b hm)
    simp only [pairLookup] at h ⊢
    by_cases hua : u = a
    · subst hua
      simp only [ite_true, Option.some.injEq] at h
      subst h
      simp [Ne.symm hab_ne]
    · by_cases hub : u = b
      · subst hub
        simp only [hua, ite_false, ite_true, Option.some.injEq] at h
        subst h
        simp
      · simp only [hua, hub, ite_false] at h
        have hv_mem : v ∈ pairsToVerts rest := by
          have hv_is := pairLookup_symm rest hnd_rest u v h
          exact (pairLookup_isSome_iff rest v).mp (by simp [hv_is])
        have hva : v ≠ a := fun heq => ha_not_rest (heq ▸ hv_mem)
        have hvb : v ≠ b := fun heq => hb_not (heq ▸ hv_mem)
        simp only [hva, hvb, ite_false]
        exact pairLookup_symm rest hnd_rest u v h

private theorem pairLookup_adj {n : Nat} {G : SimpleGraph n} :
    ∀ (P : List (Fin n × Fin n)),
      (∀ p, p ∈ P → G.adj p.1 p.2) →
      ∀ u v, pairLookup P u = some v → G.adj u v
  | [], _, _, _, h => by simp [pairLookup] at h
  | (a, b) :: rest, hadj, u, v, h => by
    simp only [pairLookup] at h
    by_cases hua : u = a
    · subst hua
      simp only [ite_true, Option.some.injEq] at h
      subst h
      exact hadj (u, b) (List.mem_cons_self ..)
    · by_cases hub : u = b
      · subst hub
        simp only [hua, ite_false, ite_true, Option.some.injEq] at h
        subst h
        exact G.symm a u (hadj (a, u) (List.mem_cons_self ..))
      · simp only [hua, hub, ite_false] at h
        exact pairLookup_adj rest (fun p hp => hadj p (List.mem_cons_of_mem _ hp)) u v h

private theorem augChain_edges_adj {n : Nat} {G : SimpleGraph n} {M : Matching G} :
    ∀ (P : List (Fin n × Fin n)), IsAugChain G M P → ∀ p, p ∈ P → G.adj p.1 p.2
  | [], h => False.elim h
  | [(a, b)], ⟨hab, _⟩ => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hnil
    · exact hab
    · cases hnil
  | (a, b) :: (c, d) :: rest, ⟨hab, _, hrest⟩ => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact hab
    · exact augChain_edges_adj ((c, d) :: rest) hrest p htail

/-- Every vertex in `P` whose `M`-mate exists has that `M`-mate also in `P`. -/
private theorem augChain_mate_closed {n : Nat} {G : SimpleGraph n} {M : Matching G} :
    ∀ (P : List (Fin n × Fin n)), IsAugChain G M P →
      (match P with | [] => True | (a, _) :: _ => M.mate a = none ∨ ∃ prev, M.mate a = some prev) →
      ∀ u v, u ∈ pairsToVerts P → M.mate u = some v →
        (match P with | [] => False | (a, _) :: _ => u = a) ∨ v ∈ pairsToVerts P := by
  intro P
  induction P with
  | nil => intro h; exact False.elim h
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    cases rest with
    | nil =>
      intro ⟨_, hmb⟩ _ u v hu hmu
      simp only [pairsToVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · rw [hmb] at hmu; cases hmu
    | cons cd rest' =>
      rcases cd with ⟨c, d⟩
      intro ⟨_, hmb, hrest⟩ _ u v hu hmu
      change u ∈ a :: b :: pairsToVerts ((c, d) :: rest') at hu
      rcases List.mem_cons.mp hu with rfl | hu1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hu1 with rfl | hu_rest
        · rw [hmb] at hmu
          have hvc : c = v := Option.some.inj hmu
          subst hvc
          exact Or.inr (List.mem_cons_of_mem a (List.mem_cons_of_mem u (List.mem_cons_self ..)))
        · rcases ih hrest (Or.inr ⟨b, M.symm_of_mate b c hmb⟩) u v hu_rest hmu with rfl | hv_rest
          · have hmb' := M.symm_of_mate b u hmb
            rw [hmb'] at hmu
            have hvb : b = v := Option.some.inj hmu
            subst hvb
            exact Or.inr (List.mem_cons_of_mem a (List.mem_cons_self ..))
          · exact Or.inr (List.mem_cons_of_mem a (List.mem_cons_of_mem b hv_rest))

/-- For an `M`-augmenting path `P`, no edge of `M` crosses between `P` and `¬ P`. -/
theorem augPath_mate_closed {n : Nat} {G : SimpleGraph n} {M : Matching G}
    {P : List (Fin n × Fin n)} (hP : IsAugmentingPath G M P)
    {u v : Fin n} (hmu : M.mate u = some v) :
    u ∈ pairsToVerts P ↔ v ∈ pairsToVerts P := by
  cases P with
  | nil => exact False.elim hP.2
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    rcases hP with ⟨_, hma, hchain⟩
    constructor
    · intro hu
      rcases augChain_mate_closed ((a, b) :: rest) hchain (Or.inl hma) u v hu hmu with rfl | hv
      · rw [hma] at hmu; cases hmu
      · exact hv
    · intro hv
      have hmv := M.symm_of_mate u v hmu
      rcases augChain_mate_closed ((a, b) :: rest) hchain (Or.inl hma) v u hv hmv with rfl | hu
      · rw [hma] at hmv; cases hmv
      · exact hu

/--
  Symmetric-difference augmentation `symDiff M P`:
  Replaces matching edges along `P` with the alternating non-matching edges of `P`,
  leaving all vertices outside `P` unchanged.
-/
def augment {n : Nat} {G : SimpleGraph n} (M : Matching G)
    (P : List (Fin n × Fin n)) (hP : IsAugmentingPath G M P) : Matching G where
  mate u :=
    match pairLookup P u with
    | some v => some v
    | none => M.mate u
  adj_of_mate u v h := by
    cases hpl : pairLookup P u with
    | some w =>
      rw [hpl] at h
      have hvw : w = v := Option.some.inj h
      subst hvw
      have hchain : IsAugChain G M P := by
        cases P with
        | nil => exact False.elim hP.2
        | cons _ _ => exact hP.2.2
      exact pairLookup_adj P (augChain_edges_adj P hchain) u w hpl
    | none =>
      rw [hpl] at h
      exact M.adj_of_mate u v h
  symm_of_mate u v h := by
    cases hpl : pairLookup P u with
    | some w =>
      rw [hpl] at h
      have hvw : w = v := Option.some.inj h
      subst hvw
      have hsym := pairLookup_symm P hP.1 u w hpl
      simp [hsym]
    | none =>
      rw [hpl] at h
      have hu_not : u ∉ pairsToVerts P := (pairLookup_none_iff P u).mp hpl
      have hv_not : v ∉ pairsToVerts P := fun hv => hu_not ((augPath_mate_closed hP h).mpr hv)
      have hplv : pairLookup P v = none := (pairLookup_none_iff P v).mpr hv_not
      simp [hplv, M.symm_of_mate u v h]

/-- Endpoints of an augmenting path: the terminal vertex `b_end` lies in the tail of `pairsToVerts P`. -/
private theorem augChain_has_two_exposed {n : Nat} {G : SimpleGraph n} {M : Matching G} :
    ∀ (a b : Fin n) (rest : List (Fin n × Fin n)), IsAugChain G M ((a, b) :: rest) →
      ∃ b_end, b_end ∈ b :: pairsToVerts rest ∧ M.mate b_end = none ∧
        ∀ x, x ∈ pairsToVerts ((a, b) :: rest) →
          x ≠ a → x ≠ b_end → (M.mate x).isSome = true := by
  intro a b rest
  induction rest generalizing a b with
  | nil =>
    intro ⟨_, hmb⟩
    refine ⟨b, List.mem_cons_self .., hmb, ?_⟩
    intro x hx hxa hxb
    simp only [pairsToVerts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hxa rfl)
    · exact False.elim (hxb rfl)
  | cons cd rest' ih =>
    rcases cd with ⟨c, d⟩
    intro ⟨_, hmb, hrest⟩
    rcases ih c d hrest with ⟨b_end, hb_mem, hb_exp, hmid⟩
    refine ⟨b_end, List.mem_cons_of_mem b (List.mem_cons_of_mem c hb_mem), hb_exp, ?_⟩
    intro x hx hxa hxb_end
    change x ∈ a :: b :: pairsToVerts ((c, d) :: rest') at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact False.elim (hxa rfl)
    · rcases List.mem_cons.mp hx1 with rfl | hx_rest
      · simp [hmb]
      · by_cases hxc : x = c
        · subst hxc
          simp [M.symm_of_mate b x hmb]
        · exact hmid x hx_rest hxc hxb_end

/-- Helper: adding two distinct newly-true elements increases `countP` by 2. -/
private theorem countP_add_two {n : Nat} (p q : Fin n → Bool) (a b : Fin n)
    (hab : a ≠ b)
    (hpa : p a = false) (hqa : q a = true)
    (hpb : p b = false) (hqb : q b = true)
    (hother : ∀ x, x ≠ a → x ≠ b → q x = p x) :
    (List.finRange n).countP q = (List.finRange n).countP p + 2 := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup → a ∈ L → b ∈ L →
      L.countP q = L.countP p + 2 := by
    intro L
    induction L with
    | nil => intro _ ha; cases ha
    | cons x rest ih =>
      intro hnd ha hb
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_rest⟩
      simp only [List.countP_cons]
      by_cases hxa : x = a
      · subst hxa
        have hb_rest : b ∈ rest := by
          rcases List.mem_cons.mp hb with rfl | hr
          · exact False.elim (hab rfl)
          · exact hr
        have h1 : ∀ (K : List (Fin n)), K.Nodup → b ∈ K → x ∉ K →
            K.countP q = K.countP p + 1 := by
          intro K
          induction K with
          | nil => intro _ hbK; cases hbK
          | cons y ys ihy =>
            intro hndK hbK hxK
            rcases List.nodup_cons.mp hndK with ⟨hy_not, hnd_ys⟩
            have hyx : y ≠ x := fun h => hxK (h ▸ List.mem_cons_self ..)
            have hx_ys : x ∉ ys := fun h => hxK (List.mem_cons_of_mem y h)
            simp only [List.countP_cons]
            by_cases hyb : y = b
            · subst hyb
              have heq_ys : ys.countP q = ys.countP p := by
                have : ∀ z, z ∈ ys → q z = p z := fun z hz =>
                  hother z (fun h => hx_ys (h ▸ hz)) (fun h => hy_not (h ▸ hz))
                clear ihy hndK hbK hxK hnd_ys hy_not hyx hx_ys
                induction ys with
                | nil => rfl
                | cons w ws ihw =>
                  simp only [List.countP_cons, this w (List.mem_cons_self ..),
                    ihw (fun z hz => this z (List.mem_cons_of_mem w hz))]
              simp [hpb, hqb, heq_ys]
            · have hb_ys : b ∈ ys := by
                rcases List.mem_cons.mp hbK with rfl | hr
                · exact False.elim (hyb rfl)
                · exact hr
              rw [hother y hyx hyb, ihy hnd_ys hb_ys hx_ys]
              cases p y <;> simp <;> omega
        rw [hpa, hqa, h1 rest hnd_rest hb_rest hx_not]
        simp
      · by_cases hxb : x = b
        · subst hxb
          have ha_rest : a ∈ rest := by
            rcases List.mem_cons.mp ha with rfl | hr
            · exact False.elim (hab rfl)
            · exact hr
          have h1 : ∀ (K : List (Fin n)), K.Nodup → a ∈ K → x ∉ K →
              K.countP q = K.countP p + 1 := by
            intro K
            induction K with
            | nil => intro _ haK; cases haK
            | cons y ys ihy =>
              intro hndK haK hxK
              rcases List.nodup_cons.mp hndK with ⟨hy_not, hnd_ys⟩
              have hyx : y ≠ x := fun h => hxK (h ▸ List.mem_cons_self ..)
              have hx_ys : x ∉ ys := fun h => hxK (List.mem_cons_of_mem y h)
              simp only [List.countP_cons]
              by_cases hya : y = a
              · subst hya
                have heq_ys : ys.countP q = ys.countP p := by
                  have : ∀ z, z ∈ ys → q z = p z := fun z hz =>
                    hother z (fun h => hy_not (h ▸ hz)) (fun h => hx_ys (h ▸ hz))
                  clear ihy hndK haK hxK hnd_ys hy_not hyx hx_ys
                  induction ys with
                  | nil => rfl
                  | cons w ws ihw =>
                    simp only [List.countP_cons, this w (List.mem_cons_self ..),
                      ihw (fun z hz => this z (List.mem_cons_of_mem w hz))]
                simp [hpa, hqa, heq_ys]
              · have ha_ys : a ∈ ys := by
                  rcases List.mem_cons.mp haK with rfl | hr
                  · exact False.elim (hya rfl)
                  · exact hr
                rw [hother y hya hyx, ihy hnd_ys ha_ys hx_ys]
                cases p y <;> simp <;> omega
          rw [hpb, hqb, h1 rest hnd_rest ha_rest hx_not]
          simp
        · have ha_rest : a ∈ rest := by
            rcases List.mem_cons.mp ha with rfl | hr
            · exact False.elim (hxa rfl)
            · exact hr
          have hb_rest : b ∈ rest := by
            rcases List.mem_cons.mp hb with rfl | hr
            · exact False.elim (hxb rfl)
            · exact hr
          rw [hother x hxa hxb, ih hnd_rest ha_rest hb_rest]
          cases p x <;> simp <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a) (List.mem_finRange b)

/--
  **Theorem 1 (Augmentation Theorem):**
  Flipping matching `M` along an `M`-augmenting path `P` produces a valid matching
  `augment M P hP` whose cardinality is strictly `M.size + 1`.
-/
theorem augment_size {n : Nat} {G : SimpleGraph n} (M : Matching G)
    (P : List (Fin n × Fin n)) (hP : IsAugmentingPath G M P) :
    (augment M P hP).size = M.size + 1 := by
  cases P with
  | nil => exact False.elim hP.2
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    rcases hP with ⟨hnd, hma, hchain⟩
    rcases augChain_has_two_exposed a b rest hchain with
      ⟨b_end, hb_tail, hb_exp, hmid⟩
    have ha_mem : a ∈ pairsToVerts ((a, b) :: rest) := List.mem_cons_self ..
    have hb_mem : b_end ∈ pairsToVerts ((a, b) :: rest) := List.mem_cons_of_mem a hb_tail
    have hab_ne : a ≠ b_end := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hb_tail)
    have hmc : (augment M ((a, b) :: rest) ⟨hnd, hma, hchain⟩).matchedCount = M.matchedCount + 2 := by
      refine countP_add_two
        (fun v => (M.mate v).isSome)
        (fun v => ((augment M ((a, b) :: rest) ⟨hnd, hma, hchain⟩).mate v).isSome)
        a b_end hab_ne ?_ ?_ ?_ ?_ ?_
      · simp [hma]
      · simp only [augment]
        cases hpl : pairLookup ((a, b) :: rest) a with
        | none => exact False.elim ((pairLookup_none_iff _ a).mp hpl ha_mem)
        | some _ => rfl
      · simp [hb_exp]
      · simp only [augment]
        cases hpl : pairLookup ((a, b) :: rest) b_end with
        | none => exact False.elim ((pairLookup_none_iff _ b_end).mp hpl hb_mem)
        | some _ => rfl
      · intro x hxa hxb
        simp only [augment]
        cases hpl : pairLookup ((a, b) :: rest) x with
        | none => rfl
        | some _ =>
          have hx_mem : x ∈ pairsToVerts ((a, b) :: rest) :=
            (pairLookup_isSome_iff _ x).mp (by simp [hpl])
          simp [hmid x hx_mem hxa hxb]
    have h1 := M.matchedCount_eq_two_mul_size
    have h2 := (augment M ((a, b) :: rest) ⟨hnd, hma, hchain⟩).matchedCount_eq_two_mul_size
    omega

/-! ### Symmetric-Difference Alternating Paths & Berge's Theorem -/

/-- Two-step transition `u →_{M'} v →_M w`. -/
def step2 {n : Nat} {G : SimpleGraph n} (M M' : Matching G) (u : Fin n) : Option (Fin n) :=
  match M'.mate u with
  | none => none
  | some v => M.mate v

/-- Inverse two-step transition `w →_M v →_{M'} u`. -/
def invStep2 {n : Nat} {G : SimpleGraph n} (M M' : Matching G) (w : Fin n) : Option (Fin n) :=
  match M.mate w with
  | none => none
  | some v => M'.mate v

theorem step2_iff_invStep2 {n : Nat} {G : SimpleGraph n} (M M' : Matching G) (u w : Fin n) :
    step2 M M' u = some w ↔ invStep2 M M' w = some u := by
  constructor
  · intro h
    simp only [step2] at h
    cases hm' : M'.mate u with
    | none => rw [hm'] at h; cases h
    | some v =>
      rw [hm'] at h
      simp only [invStep2, M.symm_of_mate v w h, M'.symm_of_mate u v hm']
  · intro h
    simp only [invStep2] at h
    cases hm : M.mate w with
    | none => rw [hm] at h; cases h
    | some v =>
      rw [hm] at h
      simp only [step2, M'.symm_of_mate v u h, M.symm_of_mate w v hm]

theorem step2_inj {n : Nat} {G : SimpleGraph n} (M M' : Matching G) {u₁ u₂ w : Fin n}
    (h₁ : step2 M M' u₁ = some w) (h₂ : step2 M M' u₂ = some w) : u₁ = u₂ := by
  have hi₁ := (step2_iff_invStep2 M M' u₁ w).mp h₁
  have hi₂ := (step2_iff_invStep2 M M' u₂ w).mp h₂
  rw [hi₁] at hi₂
  exact Option.some.inj hi₂

/-- `k`-fold iteration of a partial function `f : α → Option α`. -/
def iterOpt {α : Type} (f : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | k + 1, x =>
    match f x with
    | none => none
    | some y => iterOpt f k y

theorem iterOpt_succ_right {α : Type} (f : α → Option α) :
    ∀ k x z, iterOpt f (k + 1) x = some z ↔ ∃ y, iterOpt f k x = some y ∧ f y = some z := by
  intro k
  induction k with
  | zero =>
    intro x z
    cases hf : f x <;> simp [iterOpt, hf]
  | succ k ih =>
    intro x z
    simp only [iterOpt]
    cases hfx : f x with
    | none => simp
    | some y => exact ih y z

theorem iterOpt_step2_iff_invStep2 {n : Nat} {G : SimpleGraph n} (M M' : Matching G) :
    ∀ k u w, iterOpt (step2 M M') k u = some w ↔ iterOpt (invStep2 M M') k w = some u := by
  intro k
  induction k with
  | zero =>
    intro u w
    simp [iterOpt, eq_comm]
  | succ k ih =>
    intro u w
    rw [iterOpt_succ_right]
    constructor
    · rintro ⟨y, hy, hyw⟩
      have hwy : invStep2 M M' w = some y := (step2_iff_invStep2 M M' y w).mp hyw
      simp only [iterOpt, hwy]
      exact (ih u y).mp hy
    · intro h
      simp only [iterOpt] at h
      cases hwy : invStep2 M M' w with
      | none => rw [hwy] at h; cases h
      | some y =>
        rw [hwy] at h
        exact ⟨y, (ih u y).mpr h, (step2_iff_invStep2 M M' y w).mpr hwy⟩

/-- Starting from `u` with `invStep2 u = none`, all iterates `iterOpt (step2) i u` are distinct. -/
private theorem iterOpt_step2_inj {n : Nat} {G : SimpleGraph n} (M M' : Matching G)
    {u : Fin n} (hno_prev : invStep2 M M' u = none) :
    ∀ {i j : Nat} {x : Fin n},
      iterOpt (step2 M M') i u = some x →
      iterOpt (step2 M M') j u = some x → i = j := by
  intro i
  induction i with
  | zero =>
    intro j x hi hj
    simp only [iterOpt, Option.some.injEq] at hi
    subst hi
    cases j with
    | zero => rfl
    | succ j' =>
      rcases (iterOpt_succ_right (step2 M M') j' u u).mp hj with ⟨y, _, hyu⟩
      have hinv := (step2_iff_invStep2 M M' y u).mp hyu
      rw [hno_prev] at hinv
      cases hinv
  | succ i ih =>
    intro j x hi hj
    cases j with
    | zero =>
      simp only [iterOpt, Option.some.injEq] at hj
      subst hj
      rcases (iterOpt_succ_right (step2 M M') i u u).mp hi with ⟨y, _, hyu⟩
      have hinv := (step2_iff_invStep2 M M' y u).mp hyu
      rw [hno_prev] at hinv
      cases hinv
    | succ j' =>
      rcases (iterOpt_succ_right (step2 M M') i u x).mp hi with ⟨yi, hyi, hxi⟩
      rcases (iterOpt_succ_right (step2 M M') j' u x).mp hj with ⟨yj, hyj, hxj⟩
      have hy_eq : yi = yj := step2_inj M M' hxi hxj
      subst hy_eq
      exact congrArg Nat.succ (ih hyi hyj)

/-- Collect the list of iterates `[u, step2 u, ..., step2^k u]`. -/
private def iterList {α : Type} (f : α → Option α) : Nat → α → List α
  | 0, x => [x]
  | k + 1, x =>
    match f x with
    | none => [x]
    | some y => x :: iterList f k y

/-- Because `Fin n` is finite, iterating `step2` from `u` with `invStep2 u = none` must terminate in `≤ n` steps. -/
private theorem exists_terminal_step2 {n : Nat} {G : SimpleGraph n} (M M' : Matching G)
    {u : Fin n} (hno_prev : invStep2 M M' u = none) :
    ∃ k w, iterOpt (step2 M M') k u = some w ∧ step2 M M' w = none := by
  -- Proof by contradiction: if `iterOpt k u` is `some` for all `k ≤ n`, we get `n + 1` distinct `Fin n` elements
  by_cases h : ∃ k w, iterOpt (step2 M M') k u = some w ∧ step2 M M' w = none
  · exact h
  · exfalso
    have hall : ∀ k, (iterOpt (step2 M M') k u).isSome = true := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        cases hk : iterOpt (step2 M M') k u with
        | none => rw [hk] at ih; cases ih
        | some w =>
          cases hsw : step2 M M' w with
          | none => exact False.elim (h ⟨k, w, hk, hsw⟩)
          | some w' =>
            have hsucc : iterOpt (step2 M M') (k + 1) u = some w' :=
              (iterOpt_succ_right (step2 M M') k u w').mpr ⟨w, hk, hsw⟩
            simp [hsucc]
    -- Build `n + 1` distinct vertices from `k = 0, ..., n`
    let g : Nat → Fin n := fun k => (iterOpt (step2 M M') k u).getD u
    have hg_some : ∀ k, iterOpt (step2 M M') k u = some (g k) := by
      intro k
      have hk := hall k
      cases hval : iterOpt (step2 M M') k u with
      | none => rw [hval] at hk; cases hk
      | some w => simp [g, hval]
    let L := (List.range (n + 1)).map g
    have hnd : L.Nodup := by
      have : ∀ (m : Nat), ((List.range m).map g).Nodup := by
        intro m
        induction m with
        | zero => exact List.nodup_nil
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
          refine List.nodup_append.mpr ⟨ihm, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
          intro x hx y hy hxy
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          simp only [List.mem_singleton] at hy
          subst hy
          have hi_lt : i < m := List.mem_range.mp hi
          have heq_im : i = m := iterOpt_step2_inj M M' hno_prev (hg_some i) (hxy ▸ hg_some m)
          omega
      exact this (n + 1)
    have hle := nodup_fin_length_le L hnd
    simp [L] at hle
    omega

/-- Build the pair list `[(u₀, M' u₀), ..., (u_k, M' u_k)]` along `step2`. -/
private def buildAugPairs {n : Nat} {G : SimpleGraph n} (M M' : Matching G) :
    Nat → Fin n → List (Fin n × Fin n)
  | 0, u =>
    match M'.mate u with
    | some v => [(u, v)]
    | none => []
  | k + 1, u =>
    match M'.mate u with
    | some v =>
      match M.mate v with
      | some w => (u, v) :: buildAugPairs M M' k w
      | none => [(u, v)]
    | none => []

private theorem buildAugPairs_isAugChain {n : Nat} {G : SimpleGraph n} (M M' : Matching G) :
    ∀ k u w v,
      iterOpt (step2 M M') k u = some w →
      M'.mate w = some v →
      M.mate v = none →
      IsAugChain G M (buildAugPairs M M' k u) := by
  intro k
  induction k with
  | zero =>
    intro u w v hu hmw hmv
    simp only [iterOpt, Option.some.injEq] at hu
    subst hu
    simp only [buildAugPairs, hmw, IsAugChain]
    exact ⟨M'.adj_of_mate u v hmw, hmv⟩
  | succ k ih =>
    intro u w v hu hmw hmv
    simp only [iterOpt] at hu
    cases hsu : step2 M M' u with
    | none => rw [hsu] at hu; cases hu
    | some u' =>
      rw [hsu] at hu
      simp only [step2] at hsu
      cases hmu : M'.mate u with
      | none => rw [hmu] at hsu; cases hsu
      | some v₀ =>
        rw [hmu] at hsu
        have hchain_tail := ih u' w v hu hmw hmv
        have htail_cons : ∃ c d rest, buildAugPairs M M' k u' = (c, d) :: rest ∧ c = u' := by
          cases k with
          | zero =>
            simp only [iterOpt, Option.some.injEq] at hu
            subst hu
            exact ⟨u', v, [], by simp [buildAugPairs, hmw], rfl⟩
          | succ k' =>
            simp only [iterOpt] at hu
            cases hsu' : step2 M M' u' with
            | none => rw [hsu'] at hu; cases hu
            | some u'' =>
              simp only [step2] at hsu'
              cases hmu' : M'.mate u' with
              | none => rw [hmu'] at hsu'; cases hsu'
              | some v₁ =>
                rw [hmu'] at hsu'
                exact ⟨u', v₁, buildAugPairs M M' k' u'', by simp [buildAugPairs, hmu', hsu'], rfl⟩
        rcases htail_cons with ⟨c, d, rest, htail_eq, rfl⟩
        simp only [buildAugPairs, hmu, hsu, htail_eq]
        exact ⟨M'.adj_of_mate u v₀ hmu, hsu, htail_eq ▸ hchain_tail⟩

private theorem mem_buildAugPairs_verts {n : Nat} {G : SimpleGraph n} (M M' : Matching G) :
    ∀ k u w v x,
      iterOpt (step2 M M') k u = some w →
      M'.mate w = some v →
      M.mate v = none →
      x ∈ pairsToVerts (buildAugPairs M M' k u) →
      (∃ i, i ≤ k ∧ iterOpt (step2 M M') i u = some x) ∨
      (∃ i a, i ≤ k ∧ iterOpt (step2 M M') i u = some a ∧ M'.mate a = some x) := by
  intro k
  induction k with
  | zero =>
    intro u w v x hu hmw _ hx
    simp only [iterOpt, Option.some.injEq] at hu
    subst hu
    simp only [buildAugPairs, hmw, pairsToVerts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, Nat.le_refl 0, rfl⟩
    · exact Or.inr ⟨0, u, Nat.le_refl 0, rfl, hmw⟩
  | succ k ih =>
    intro u w v x hu hmw hmv hx
    simp only [iterOpt] at hu
    cases hsu : step2 M M' u with
    | none => rw [hsu] at hu; cases hu
    | some u' =>
      rw [hsu] at hu
      have hsu_copy := hsu
      simp only [step2] at hsu_copy
      cases hmu : M'.mate u with
      | none => rw [hmu] at hsu_copy; cases hsu_copy
      | some v₀ =>
        rw [hmu] at hsu_copy
        simp only [buildAugPairs, hmu, hsu_copy, pairsToVerts, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx_tail
        · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
        · exact Or.inr ⟨0, u, Nat.zero_le _, rfl, hmu⟩
        · rcases ih u' w v x hu hmw hmv hx_tail with ⟨i, hik, hi⟩ | ⟨i, a, hik, hi, ha⟩
          · exact Or.inl ⟨i + 1, Nat.succ_le_succ hik, by simp [iterOpt, hsu, hi]⟩
          · exact Or.inr ⟨i + 1, a, Nat.succ_le_succ hik, by simp [iterOpt, hsu, hi], ha⟩

/-- Even and odd vertices along an augmenting path from `u` (`M.mate u = none`) to `v` (`M.mate v = none`) are disjoint! -/
private theorem even_ne_odd_along_aug {n : Nat} {G : SimpleGraph n} (M M' : Matching G)
    {u w v : Fin n} {k : Nat}
    (hmu : M.mate u = none)
    (hkw : iterOpt (step2 M M') k u = some w)
    (hmw : M'.mate w = some v)
    (hmv : M.mate v = none) :
    ∀ i j a b, i ≤ k → j ≤ k →
      iterOpt (step2 M M') i u = some a →
      iterOpt (step2 M M') j u = some b →
      M'.mate b = some a → False := by
  intro i
  induction i with
  | zero =>
    intro j a b _ hjk hi hj hba
    simp only [iterOpt, Option.some.injEq] at hi
    subst hi
    -- `a = u` has `M.mate u = none`, while `M'.mate b = some u`, so `step2 b = M.mate u = none`.
    -- Thus `j` must equal `k` (otherwise `step2 b = some _`).
    have hjk_eq : j = k := by
      cases Nat.lt_or_eq_of_le hjk with
      | inr heq => exact heq
      | inl hlt =>
        -- Since `j < k` and `iterOpt k u = some w`, `iterOpt (j + 1) u` is `some _`
        have hstep_some : ∃ c, step2 M M' b = some c := by
          have : ∀ m d, iterOpt (step2 M M') (j + 1 + m) u = some d → ∃ c, step2 M M' b = some c := by
            intro m
            induction m with
            | zero =>
              intro d hd
              rcases (iterOpt_succ_right (step2 M M') j u d).mp hd with ⟨b', hb', hbd⟩
              rw [hj] at hb'
              have := Option.some.inj hb'
              subst this
              exact ⟨d, hbd⟩
            | succ m ihm =>
              intro d hd
              rcases (iterOpt_succ_right (step2 M M') (j + 1 + m) u d).mp hd with ⟨d', hd', _⟩
              exact ihm d' hd'
          have heq_k : j + 1 + (k - (j + 1)) = k := by omega
          exact this (k - (j + 1)) w (by rwa [heq_k])
        rcases hstep_some with ⟨c, hc⟩
        simp [step2, hba, hmu] at hc
    rw [hjk_eq] at hj
    rw [hkw] at hj
    have hbw : b = w := Option.some.inj hj.symm
    rw [hbw] at hba
    -- Now `M'.mate w = some u` and `M'.mate w = some v`, so `u = v`!
    -- Show by induction on `t ≤ k` that `iterOpt t u = some x → iterOpt (k - t) u = some y → M'.mate y = some x`
    have hpal : ∀ t, t ≤ k → ∀ x y,
        iterOpt (step2 M M') t u = some x →
        iterOpt (step2 M M') (k - t) u = some y →
        M'.mate y = some x := by
      intro t
      induction t with
      | zero =>
        intro _ x y hx hy
        simp only [iterOpt, Option.some.injEq] at hx
        subst hx
        simp only [Nat.sub_zero] at hy
        rw [hkw] at hy
        have := Option.some.inj hy.symm
        subst this
        exact hba
      | succ t iht =>
        intro htk x y hx hy
        rcases (iterOpt_succ_right (step2 M M') t u x).mp hx with ⟨x_prev, hx_prev, hstep_x⟩
        -- `iterOpt (k - t) u = some y_next` where `step2 y = some y_next`
        have hkt : k - t = (k - (t + 1)) + 1 := by omega
        -- We need `iterOpt (k - t) u` to be `some y_next`
        have hy_next_ex : ∃ y_next, iterOpt (step2 M M') (k - t) u = some y_next := by
          have : ∀ m d, iterOpt (step2 M M') ((k - t) + m) u = some d →
              ∃ y_next, iterOpt (step2 M M') (k - t) u = some y_next := by
            intro m
            induction m with
            | zero => intro d hd; exact ⟨d, hd⟩
            | succ m ihm =>
              intro d hd
              rcases (iterOpt_succ_right (step2 M M') ((k - t) + m) u d).mp hd with ⟨d', hd', _⟩
              exact ihm d' hd'
          have hadd : (k - t) + t = k := by omega
          exact this t w (by rwa [hadd])
        rcases hy_next_ex with ⟨y_next, hy_next⟩
        have hy_step : step2 M M' y = some y_next := by
          rw [hkt] at hy_next
          rcases (iterOpt_succ_right (step2 M M') (k - (t + 1)) u y_next).mp hy_next with ⟨y', hy', hyy'⟩
          rw [hy] at hy'
          have := Option.some.inj hy'
          subst this
          exact hyy'
        have hm'_yx : M'.mate y_next = some x_prev := iht (by omega) x_prev y_next hx_prev hy_next
        -- Now `step2 x_prev = some x` means `M'.mate x_prev = some y_next` (by symm of `hm'_yx`),
        -- so `M.mate y_next = some x`!
        -- And `step2 y = some y_next` means `∃ z, M'.mate y = some z ∧ M.mate z = some y_next`!
        -- Since `M.mate y_next = some x` and `M.mate y_next = some z`, we get `z = x`, hence `M'.mate y = some x`!
        have hm'_xy : M'.mate x_prev = some y_next := M'.symm_of_mate y_next x_prev hm'_yx
        simp only [step2, hm'_xy] at hstep_x
        simp only [step2] at hy_step
        cases hmy : M'.mate y with
        | none => rw [hmy] at hy_step; cases hy_step
        | some z =>
          rw [hmy] at hy_step
          have hmz := M.symm_of_mate z y_next hy_step
          rw [hstep_x] at hmz
          have hxz : x = z := Option.some.inj hmz
          subst hxz
          rfl
    -- Now pick the midpoint `t = k / 2`!
    have hex_t : ∀ t, t ≤ k → ∃ x, iterOpt (step2 M M') t u = some x := by
      intro t htk
      have : ∀ m d, iterOpt (step2 M M') (t + m) u = some d → ∃ x, iterOpt (step2 M M') t u = some x := by
        intro m
        induction m with
        | zero => intro d hd; exact ⟨d, hd⟩
        | succ m ihm =>
          intro d hd
          rcases (iterOpt_succ_right (step2 M M') (t + m) u d).mp hd with ⟨d', hd', _⟩
          exact ihm d' hd'
      have hadd : t + (k - t) = k := by omega
      exact this (k - t) w (by rwa [hadd])
    by_cases heven : k % 2 = 0
    · -- `k = 2m`: at `t = k / 2`, `k - t = t`, so `M'.mate x = some x` -> loopless contradiction!
      have ht_le : k / 2 ≤ k := by omega
      rcases hex_t (k / 2) ht_le with ⟨x, hx⟩
      have hkt : k - k / 2 = k / 2 := by omega
      have hloop := hpal (k / 2) ht_le x x hx (by rwa [hkt])
      exact M'.ne_of_mate hloop rfl
    · -- `k = 2m + 1`: at `t = k / 2`, `k - t = t + 1`, so `step2 x = some y` and `M'.mate y = some x`
      -- -> `M'.mate x = some y` -> `M.mate y = some y` -> loopless contradiction!
      have ht_le : k / 2 ≤ k := by omega
      have ht1_le : k / 2 + 1 ≤ k := by omega
      rcases hex_t (k / 2) ht_le with ⟨x, hx⟩
      rcases hex_t (k / 2 + 1) ht1_le with ⟨y, hy⟩
      have hkt : k - k / 2 = k / 2 + 1 := by omega
      have hm'_yx : M'.mate y = some x := hpal (k / 2) ht_le x y hx (hkt ▸ hy)
      have hm'_xy : M'.mate x = some y := M'.symm_of_mate y x hm'_yx
      rcases (iterOpt_succ_right (step2 M M') (k / 2) u y).mp hy with ⟨x', hx', hstep_xy⟩
      rw [hx] at hx'
      have := Option.some.inj hx'
      subst this
      simp only [step2, hm'_xy] at hstep_xy
      exact M.ne_of_mate hstep_xy rfl
  | succ i ih =>
    intro j a b hik hjk hi hj hba
    rcases (iterOpt_succ_right (step2 M M') i u a).mp hi with ⟨a_prev, ha_prev, hstep_a⟩
    -- `step2 a_prev = some a` means `∃ z, M'.mate a_prev = some z ∧ M.mate z = some a`.
    simp only [step2] at hstep_a
    cases hm'_ap : M'.mate a_prev with
    | none => rw [hm'_ap] at hstep_a; cases hstep_a
    | some z =>
      rw [hm'_ap] at hstep_a
      -- `M.mate a = some z`, and `M'.mate b = some a`, so `step2 b = some z`!
      have hstep_bz : step2 M M' b = some z := by
        simp [step2, hba, M.symm_of_mate z a hstep_a]
      -- Can `j = k`? If `j = k`, `b = w`, so `a = v`, contradicting `M.mate v = none` vs `M.mate a = some z`!
      have hj_lt : j < k := by
        cases Nat.lt_or_eq_of_le hjk with
        | inl hlt => exact hlt
        | inr heq =>
          subst heq
          rw [hkw] at hj
          have hbw : b = w := Option.some.inj hj.symm
          subst hbw
          rw [hmw] at hba
          have hva : v = a := Option.some.inj hba
          subst hva
          have hma_z := M.symm_of_mate z v hstep_a
          rw [hmv] at hma_z
          cases hma_z
      have hj1 : iterOpt (step2 M M') (j + 1) u = some z :=
        (iterOpt_succ_right (step2 M M') j u z).mpr ⟨b, hj, hstep_bz⟩
      have hm'_za : M'.mate z = some a_prev := M'.symm_of_mate a_prev z hm'_ap
      exact ih (j + 1) a_prev z (by omega) (by omega) ha_prev hj1 hm'_za

private theorem buildAugPairs_nodup {n : Nat} {G : SimpleGraph n} (M M' : Matching G)
    {u w v : Fin n} {k : Nat}
    (hmu : M.mate u = none)
    (hkw : iterOpt (step2 M M') k u = some w)
    (hmw : M'.mate w = some v)
    (hmv : M.mate v = none) :
    (pairsToVerts (buildAugPairs M M' k u)).Nodup := by
  have hno_prev : invStep2 M M' u = none := by simp [invStep2, hmu]
  -- Prove for any suffix starting at index `r ≤ k`
  have hgen : ∀ (m : Nat) (r : Nat) (ur : Fin n), r + m = k →
      iterOpt (step2 M M') r u = some ur →
      (pairsToVerts (buildAugPairs M M' m ur)).Nodup := by
    intro m
    induction m with
    | zero =>
      intro r ur hrk hur
      have hr : r = k := by omega
      subst hr
      rw [hkw] at hur
      have hurw : ur = w := Option.some.inj hur.symm
      subst hurw
      simp only [buildAugPairs, hmw, pairsToVerts]
      exact List.nodup_cons.mpr ⟨by simp [M'.ne_of_mate hmw], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    | succ m ihm =>
      intro r ur hrk hur
      have hr1_le : r + 1 ≤ k := by omega
      -- `iterOpt (r + 1) u` exists
      have hex_next : ∃ u_next, iterOpt (step2 M M') (r + 1) u = some u_next := by
        have : ∀ d x, iterOpt (step2 M M') (r + 1 + d) u = some x →
            ∃ u_next, iterOpt (step2 M M') (r + 1) u = some u_next := by
          intro d
          induction d with
          | zero => intro x hx; exact ⟨x, hx⟩
          | succ d ihd =>
            intro x hx
            rcases (iterOpt_succ_right (step2 M M') (r + 1 + d) u x).mp hx with ⟨x', hx', _⟩
            exact ihd x' hx'
        have hadd : r + 1 + m = k := by omega
        exact this m w (hadd ▸ hkw)
      rcases hex_next with ⟨u_next, hu_next⟩
      have hstep_ur : step2 M M' ur = some u_next := by
        rcases (iterOpt_succ_right (step2 M M') r u u_next).mp hu_next with ⟨ur', hur', hst⟩
        rw [hur] at hur'
        have := Option.some.inj hur'
        subst this
        exact hst
      have hstep_copy := hstep_ur
      simp only [step2] at hstep_copy
      cases hmur : M'.mate ur with
      | none => rw [hmur] at hstep_copy; cases hstep_copy
      | some vr =>
        rw [hmur] at hstep_copy
        simp only [buildAugPairs, hmur, hstep_copy, pairsToVerts]
        have hnd_tail := ihm (r + 1) u_next (by omega) hu_next
        have htail_iter : iterOpt (step2 M M') m u_next = some w := by
          have : ∀ t s x y, iterOpt (step2 M M') s u = some x →
              iterOpt (step2 M M') (s + t) u = some y →
              iterOpt (step2 M M') t x = some y := by
            intro t
            induction t with
            | zero =>
              intro s x y hs hst
              simp only [Nat.add_zero] at hst
              rw [hs] at hst
              exact hst
            | succ t iht =>
              intro s x y hs hst
              have hadd : s + (t + 1) = (s + t) + 1 := by omega
              rw [hadd] at hst
              rcases (iterOpt_succ_right (step2 M M') (s + t) u y).mp hst with ⟨z, hz, hzy⟩
              exact (iterOpt_succ_right (step2 M M') t x y).mpr ⟨z, iht s x z hs hz, hzy⟩
          have hadd : (r + 1) + m = k := by omega
          exact this m (r + 1) u_next w hu_next (hadd ▸ hkw)
        have hshift : ∀ t x, iterOpt (step2 M M') t u_next = some x →
            iterOpt (step2 M M') (r + 1 + t) u = some x := by
          intro t
          induction t with
          | zero =>
            intro x hx
            simp only [iterOpt, Option.some.injEq] at hx
            subst hx
            simpa using hu_next
          | succ t iht =>
            intro x hx
            rcases (iterOpt_succ_right (step2 M M') t u_next x).mp hx with ⟨z, hz, hzx⟩
            have hadd : r + 1 + (t + 1) = (r + 1 + t) + 1 := by omega
            rw [hadd]
            exact (iterOpt_succ_right (step2 M M') (r + 1 + t) u x).mpr ⟨z, iht z hz, hzx⟩
        have hvr_not_tail : vr ∉ pairsToVerts (buildAugPairs M M' m u_next) := by
          intro hmem
          rcases mem_buildAugPairs_verts M M' m u_next w v vr htail_iter hmw hmv hmem with
            ⟨i, him, hi⟩ | ⟨i, a, him, hi, ha⟩
          · exact even_ne_odd_along_aug M M' hmu hkw hmw hmv (r + 1 + i) r vr ur
              (by omega) (by omega) (hshift i vr hi) hur hmur
          · have ha_eq_ur : a = ur := M'.mate_inj ha hmur
            subst ha_eq_ur
            have heq := iterOpt_step2_inj M M' hno_prev (hshift i a hi) hur
            omega
        have hur_not_tail : ur ∉ pairsToVerts (buildAugPairs M M' m u_next) := by
          intro hmem
          rcases mem_buildAugPairs_verts M M' m u_next w v ur htail_iter hmw hmv hmem with
            ⟨i, him, hi⟩ | ⟨i, a, him, hi, ha⟩
          · have heq := iterOpt_step2_inj M M' hno_prev (hshift i ur hi) hur
            omega
          · exact even_ne_odd_along_aug M M' hmu hkw hmw hmv r (r + 1 + i) ur a
              (by omega) (by omega) hur (hshift i a hi) ha
        have hur_ne_vr : ur ≠ vr := M'.ne_of_mate hmur
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hvr_not_tail, hnd_tail⟩⟩
        simp [hur_ne_vr, hur_not_tail]
  exact hgen k 0 u (by omega) rfl

/--
  **Theorem 2 (Symmetric-Difference Augmenting Path Existence):**
  If `M` and `M'` are matchings of `G` with `M.size < M'.size`, then there exists
  an `M`-augmenting path `P` in `G`.
-/
theorem exists_augmenting_path_of_lt {n : Nat} {G : SimpleGraph n}
    (M M' : Matching G) (hlt : M.size < M'.size) :
    ∃ P : List (Fin n × Fin n), IsAugmentingPath G M P := by
  by_cases hex : ∃ u : Fin n, M.mate u = none ∧
      ∃ k w v, iterOpt (step2 M M') k u = some w ∧ M'.mate w = some v ∧ M.mate v = none
  · rcases hex with ⟨u, hmu, k, w, v, hkw, hmw, hmv⟩
    refine ⟨buildAugPairs M M' k u, buildAugPairs_nodup M M' hmu hkw hmw hmv, ?_⟩
    have hchain := buildAugPairs_isAugChain M M' k u w v hkw hmw hmv
    cases k with
    | zero =>
      simp only [iterOpt, Option.some.injEq] at hkw
      subst hkw
      simp only [buildAugPairs, hmw] at hchain ⊢
      exact ⟨hmu, hchain⟩
    | succ k' =>
      simp only [iterOpt] at hkw
      cases hsu : step2 M M' u with
      | none => rw [hsu] at hkw; cases hkw
      | some u' =>
        have hsu_copy := hsu
        simp only [step2] at hsu_copy
        cases hmu' : M'.mate u with
        | none => rw [hmu'] at hsu_copy; cases hsu_copy
        | some v₀ =>
          rw [hmu'] at hsu_copy
          simp only [buildAugPairs, hmu', hsu_copy] at hchain ⊢
          exact ⟨hmu, hchain⟩
  · -- Contradiction: every `u ∈ A := {M-exposed ∧ M'-matched}` maps injectively into
    -- `B := {M-matched ∧ M'-exposed}`, forcing `M'.matchedCount ≤ M.matchedCount`!
    exfalso
    let pA : Fin n → Bool := fun x => (M.mate x).isNone && (M'.mate x).isSome
    let pB : Fin n → Bool := fun x => (M.mate x).isSome && (M'.mate x).isNone
    let pBoth : Fin n → Bool := fun x => (M.mate x).isSome && (M'.mate x).isSome
    -- For every `u` with `pA u = true`, its terminal vertex `w` under `step2` satisfies `pB w = true`
    have hterm : ∀ u, pA u = true →
        ∃ k w, iterOpt (step2 M M') k u = some w ∧ M'.mate w = none ∧ (M.mate w).isSome = true := by
      intro u hu
      have hmu : M.mate u = none := by
        cases h : M.mate u with
        | none => rfl
        | some _ => simp [pA, h] at hu
      have hmu' : (M'.mate u).isSome = true := by simp [pA, hmu] at hu; exact hu
      have hno_prev : invStep2 M M' u = none := by simp [invStep2, hmu]
      rcases exists_terminal_step2 M M' hno_prev with ⟨k, w, hkw, hterm_w⟩
      cases hmw' : M'.mate w with
      | some v =>
        simp only [step2, hmw'] at hterm_w
        exact False.elim (hex ⟨u, hmu, k, w, v, hkw, hmw', hterm_w⟩)
      | none =>
        have hmw_some : (M.mate w).isSome = true := by
          cases k with
          | zero =>
            simp only [iterOpt, Option.some.injEq] at hkw
            subst hkw
            simp [hmw'] at hmu'
          | succ k' =>
            rcases (iterOpt_succ_right (step2 M M') k' u w).mp hkw with ⟨w_prev, _, hst⟩
            simp only [step2] at hst
            cases hmp : M'.mate w_prev with
            | none => rw [hmp] at hst; cases hst
            | some v =>
              rw [hmp] at hst
              simp [M.symm_of_mate v w hst]
        exact ⟨k, w, hkw, hmw', hmw_some⟩
    -- Define `f : Fin n → Fin n` via `Classical.choose` sending `u ∈ A` to its terminal `w ∈ B`
    let f : Fin n → Fin n := fun u =>
      if h : pA u = true then (hterm u h).choose_spec.choose else u
    have hA_le_B : (List.finRange n).countP pA ≤ (List.finRange n).countP pB := by
      refine countP_le_of_inj pA pB f ?_ ?_
      · intro u hu
        simp only [f, hu, dite_true]
        have hspec := (hterm u hu).choose_spec.choose_spec
        simp [pB, hspec.2.1, hspec.2.2]
      · intro u₁ u₂ hu₁ hu₂ hfeq
        simp only [f, hu₁, hu₂, dite_true] at hfeq
        let k₁ := (hterm u₁ hu₁).choose
        let w₁ := (hterm u₁ hu₁).choose_spec.choose
        have hs₁ : iterOpt (step2 M M') k₁ u₁ = some w₁ ∧ M'.mate w₁ = none ∧ (M.mate w₁).isSome = true :=
          (hterm u₁ hu₁).choose_spec.choose_spec
        let k₂ := (hterm u₂ hu₂).choose
        let w₂ := (hterm u₂ hu₂).choose_spec.choose
        have hs₂ : iterOpt (step2 M M') k₂ u₂ = some w₂ ∧ M'.mate w₂ = none ∧ (M.mate w₂).isSome = true :=
          (hterm u₂ hu₂).choose_spec.choose_spec
        have hw_eq : w₁ = w₂ := hfeq
        have hmu₁ : M.mate u₁ = none := by
          cases h : M.mate u₁ with | none => rfl | some _ => simp [pA, h] at hu₁
        have hmu₂ : M.mate u₂ = none := by
          cases h : M.mate u₂ with | none => rfl | some _ => simp [pA, h] at hu₂
        have hinv₁ : iterOpt (invStep2 M M') k₁ w₁ = some u₁ :=
          (iterOpt_step2_iff_invStep2 M M' k₁ u₁ w₁).mp hs₁.1
        have hinv₂ : iterOpt (invStep2 M M') k₂ w₁ = some u₂ :=
          hw_eq ▸ (iterOpt_step2_iff_invStep2 M M' k₂ u₂ w₂).mp hs₂.1
        have hstop₁ : invStep2 M M' u₁ = none := by simp [invStep2, hmu₁]
        have hstop₂ : invStep2 M M' u₂ = none := by simp [invStep2, hmu₂]
        -- Since `invStep2` stops at `u₁` (step `k₁`) and at `u₂` (step `k₂`), `k₁ = k₂` and `u₁ = u₂`!
        have hdet : ∀ (a b : Nat) (x y z : Fin n),
            iterOpt (invStep2 M M') a x = some y → invStep2 M M' y = none →
            iterOpt (invStep2 M M') b x = some z → invStep2 M M' z = none → y = z := by
          intro a
          induction a with
          | zero =>
            intro b x y z ha hsy hb hsz
            simp only [iterOpt, Option.some.injEq] at ha
            subst ha
            cases b with
            | zero => simp only [iterOpt, Option.some.injEq] at hb; exact hb
            | succ b' =>
              simp only [iterOpt, hsy] at hb
              cases hb
          | succ a iha =>
            intro b x y z ha hsy hb hsz
            cases b with
            | zero =>
              simp only [iterOpt, Option.some.injEq] at hb
              subst hb
              simp only [iterOpt, hsz] at ha
              cases ha
            | succ b' =>
              simp only [iterOpt] at ha hb
              cases hx : invStep2 M M' x with
              | none => rw [hx] at ha; cases ha
              | some x' =>
                rw [hx] at ha hb
                exact iha b' x' y z ha hsy hb hsz
        exact hdet k₁ k₂ w₁ u₁ u₂ hinv₁ hstop₁ hinv₂ hstop₂
    -- Decompose `M'.matchedCount = countP pBoth + countP pA` and `M.matchedCount = countP pBoth + countP pB`
    have hM' : M'.matchedCount = (List.finRange n).countP pBoth + (List.finRange n).countP pA := by
      refine countP_add_disjoint pBoth pA (fun x => (M'.mate x).isSome) (List.finRange n) ?_ ?_
      · intro x; cases hm : M.mate x <;> cases hm' : M'.mate x <;> simp [pBoth, pA, hm, hm']
      · intro x; cases hm : M.mate x <;> cases hm' : M'.mate x <;> simp [pBoth, pA, hm, hm']
    have hM : M.matchedCount = (List.finRange n).countP pBoth + (List.finRange n).countP pB := by
      refine countP_add_disjoint pBoth pB (fun x => (M.mate x).isSome) (List.finRange n) ?_ ?_
      · intro x; cases hm : M.mate x <;> cases hm' : M'.mate x <;> simp [pBoth, pB, hm, hm']
      · intro x; cases hm : M.mate x <;> cases hm' : M'.mate x <;> simp [pBoth, pB, hm, hm']
    have h1 := M.matchedCount_eq_two_mul_size
    have h2 := M'.matchedCount_eq_two_mul_size
    omega

/-- A matching `M` is maximum-cardinality if no matching in `G` has strictly larger size. -/
def IsMaximumMatching {n : Nat} {G : SimpleGraph n} (M : Matching G) : Prop :=
  ∀ M' : Matching G, M'.size ≤ M.size

/--
  **Theorem 3 (Berge's Augmenting Path Theorem, Berge 1957):**
  A matching `M` in a finite undirected simple graph `G` is a maximum-cardinality
  matching if and only if `G` contains no `M`-augmenting path.
-/
theorem berge_theorem {n : Nat} {G : SimpleGraph n} (M : Matching G) :
    IsMaximumMatching M ↔ ¬ ∃ P : List (Fin n × Fin n), IsAugmentingPath G M P := by
  constructor
  · intro hmax ⟨P, hP⟩
    have hle := hmax (augment M P hP)
    have hsz := augment_size M P hP
    omega
  · intro hno M'
    exact Classical.byContradiction fun hnot => by
      have hlt : M.size < M'.size := by omega
      exact hno (exists_augmenting_path_of_lt M M' hlt)

#print axioms Algorithms.BergeAugmentingPathMatching.Matching.matchedCount_eq_two_mul_size
#print axioms Algorithms.BergeAugmentingPathMatching.augment_size
#print axioms Algorithms.BergeAugmentingPathMatching.exists_augmenting_path_of_lt
#print axioms Algorithms.BergeAugmentingPathMatching.berge_theorem

end Algorithms.BergeAugmentingPathMatching
