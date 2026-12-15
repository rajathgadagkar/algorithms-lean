/-
  Theorem 54: Closest Pair of Points — Divide-and-Conquer & Strip Packing Bound
  (Michael Ian Shamos & Dan Hoey, 1975, "Closest-Point Problems", FOCS 1975)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.ClosestPairDivideConquer

/-- 2D integer point. -/
abbrev Pt := Int × Int

/-- Exact squared Euclidean distance between two 2D integer points. -/
def dist2 (p q : Pt) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Predicate stating that `d` is a lower bound on `dist2 p q` for all distinct
    pairs `p, q` in `pts`. -/
def PairwiseDistGe (pts : List Pt) (d : Int) : Prop :=
  ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q → d ≤ dist2 p q

/-- Membership in the `2δ × δ` strip rectangle `[xm - δ, xm + δ) × [y0, y0 + δ)`. -/
def InStripBox (xm y0 δ : Int) (p : Pt) : Prop :=
  xm - δ ≤ p.1 ∧ p.1 < xm + δ ∧ y0 ≤ p.2 ∧ p.2 < y0 + δ

/-! ### Basic Metric Properties of `dist2` -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    simpa [Int.neg_mul, Int.mul_neg] using hmul

private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hab (by omega)
  exact Int.le_trans h1 h2

private theorem sq_lt_sq_of_abs_lt {a b : Int} (_hb : 0 < b) (h1 : -b < a) (h2 : a < b) :
    a * a < b * b := by
  have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
  have hexp : (b - a) * (b + a) = b * b - a * a := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a b]
    omega
  omega

/-- Symmetry of squared Euclidean distance. -/
theorem dist2_symm (p q : Pt) : dist2 p q = dist2 q p := by
  unfold dist2
  have hx : (p.1 - q.1) * (p.1 - q.1) = (q.1 - p.1) * (q.1 - p.1) := by
    have h : p.1 - q.1 = -(q.1 - p.1) := by omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hy : (p.2 - q.2) * (p.2 - q.2) = (q.2 - p.2) * (q.2 - p.2) := by
    have h : p.2 - q.2 = -(q.2 - p.2) := by omega
    rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hx, hy]

/-- Non-negativity of squared Euclidean distance. -/
theorem dist2_nonneg (p q : Pt) : 0 ≤ dist2 p q :=
  Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### Part 1: Divide-and-Conquer Strip Soundness -/

/-- **Divide-and-Conquer Strip Soundness:**
    Suppose `L` and `R` are separated by the vertical line `x = xm`
    (`p.1 ≤ xm` on `L`, `xm ≤ q.1` on `R`), with pairwise distinct squared distances
    at least `dL` in `L` and at least `dR` in `R`, and let `d = min dL dR`.
    Then any distinct pair `(p, q)` in `L ++ R` with `dist2 p q < d` must:
    1. straddle the dividing line (`(p ∈ L ∧ q ∈ R) ∨ (p ∈ R ∧ q ∈ L)`),
    2. have both `p` and `q` strictly inside the vertical strip
       `(p.1 - xm)^2 < d` and `(q.1 - xm)^2 < d`, and
    3. have vertical gap `(p.2 - q.2)^2 < d`. -/
theorem divide_conquer_strip_soundness
    (L R : List Pt) (xm dL dR : Int)
    (hLsep : ∀ p ∈ L, p.1 ≤ xm)
    (hRsep : ∀ q ∈ R, xm ≤ q.1)
    (hLmin : PairwiseDistGe L dL)
    (hRmin : PairwiseDistGe R dR)
    (p q : Pt) (hp : p ∈ L ++ R) (hq : q ∈ L ++ R) (hne : p ≠ q)
    (hlt : dist2 p q < min dL dR) :
    ((p ∈ L ∧ q ∈ R) ∨ (p ∈ R ∧ q ∈ L)) ∧
    (p.1 - xm) * (p.1 - xm) < min dL dR ∧
    (q.1 - xm) * (q.1 - xm) < min dL dR ∧
    (p.2 - q.2) * (p.2 - q.2) < min dL dR := by
  have hdL : min dL dR ≤ dL := Int.min_le_left dL dR
  have hdR : min dL dR ≤ dR := Int.min_le_right dL dR
  have hcross : (p ∈ L ∧ q ∈ R) ∨ (p ∈ R ∧ q ∈ L) := by
    simp only [List.mem_append] at hp hq
    rcases hp with hpL | hpR <;> rcases hq with hqL | hqR
    · have := hLmin p hpL q hqL hne
      omega
    · exact Or.inl ⟨hpL, hqR⟩
    · exact Or.inr ⟨hpR, hqL⟩
    · have := hRmin p hpR q hqR hne
      omega
  have hy_nonneg : 0 ≤ (p.2 - q.2) * (p.2 - q.2) := sq_nonneg _
  have hx_nonneg : 0 ≤ (p.1 - q.1) * (p.1 - q.1) := sq_nonneg _
  have hdx_lt : (p.1 - q.1) * (p.1 - q.1) < min dL dR := by
    unfold dist2 at hlt; omega
  have hdy_lt : (p.2 - q.2) * (p.2 - q.2) < min dL dR := by
    unfold dist2 at hlt; omega
  have hpx_lt : (p.1 - xm) * (p.1 - xm) < min dL dR := by
    rcases hcross with ⟨hpL, hqR⟩ | ⟨hpR, hqL⟩
    · have hp_le := hLsep p hpL
      have hq_ge := hRsep q hqR
      have h1 : (xm - p.1) * (xm - p.1) ≤ (q.1 - p.1) * (q.1 - p.1) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      have heq1 : (p.1 - xm) * (p.1 - xm) = (xm - p.1) * (xm - p.1) := by
        have h : p.1 - xm = -(xm - p.1) := by omega
        rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have heq2 : (p.1 - q.1) * (p.1 - q.1) = (q.1 - p.1) * (q.1 - p.1) := by
        have h : p.1 - q.1 = -(q.1 - p.1) := by omega
        rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have hp_ge := hRsep p hpR
      have hq_le := hLsep q hqL
      have h1 : (p.1 - xm) * (p.1 - xm) ≤ (p.1 - q.1) * (p.1 - q.1) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      omega
  have hqx_lt : (q.1 - xm) * (q.1 - xm) < min dL dR := by
    rcases hcross with ⟨hpL, hqR⟩ | ⟨hpR, hqL⟩
    · have hp_le := hLsep p hpL
      have hq_ge := hRsep q hqR
      have h1 : (q.1 - xm) * (q.1 - xm) ≤ (q.1 - p.1) * (q.1 - p.1) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      have heq2 : (p.1 - q.1) * (p.1 - q.1) = (q.1 - p.1) * (q.1 - p.1) := by
        have h : p.1 - q.1 = -(q.1 - p.1) := by omega
        rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have hp_ge := hRsep p hpR
      have hq_le := hLsep q hqL
      have h1 : (xm - q.1) * (xm - q.1) ≤ (p.1 - q.1) * (p.1 - q.1) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      have heq1 : (q.1 - xm) * (q.1 - xm) = (xm - q.1) * (xm - q.1) := by
        have h : q.1 - xm = -(xm - q.1) := by omega
        rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  exact ⟨hcross, hpx_lt, hqx_lt, hdy_lt⟩

/-- **Divide-and-Conquer Global Lower Bound Corollary:**
    If `dStrip` is a lower bound on `dist2 p q` for all distinct pairs in the
    strip `(p.1 - xm)^2 < d`, `(q.1 - xm)^2 < d` with vertical gap
    `(p.2 - q.2)^2 < d` (where `d = min dL dR`), then `min d dStrip` is a lower
    bound on all distinct pairs in `L ++ R`. -/
theorem divide_conquer_merge_correct
    (L R : List Pt) (xm dL dR dStrip : Int)
    (hLsep : ∀ p ∈ L, p.1 ≤ xm)
    (hRsep : ∀ q ∈ R, xm ≤ q.1)
    (hLmin : PairwiseDistGe L dL)
    (hRmin : PairwiseDistGe R dR)
    (hStrip : ∀ p ∈ L ++ R, ∀ q ∈ L ++ R, p ≠ q →
      (p.1 - xm) * (p.1 - xm) < min dL dR →
      (q.1 - xm) * (q.1 - xm) < min dL dR →
      (p.2 - q.2) * (p.2 - q.2) < min dL dR →
      dStrip ≤ dist2 p q) :
    PairwiseDistGe (L ++ R) (min (min dL dR) dStrip) := by
  intro p hp q hq hne
  by_cases hlt : dist2 p q < min dL dR
  · obtain ⟨_, hpx, hqx, hdy⟩ :=
      divide_conquer_strip_soundness L R xm dL dR hLsep hRsep hLmin hRmin p q hp hq hne hlt
    have hs := hStrip p hp q hq hne hpx hqx hdy
    exact Int.le_trans (Int.min_le_right _ _) hs
  · exact Int.le_trans (Int.min_le_left _ _) (by omega)

/-! ### Part 2: Constant-Size 8-Box Strip Packing Theorem -/

/-- Horizontal sub-box column index in `{0, 1, 2, 3}` (doubled coordinates). -/
def subBoxCol (xm δ : Int) (p : Pt) : Nat :=
  if 2 * p.1 < 2 * xm - δ then 0
  else if 2 * p.1 < 2 * xm then 1
  else if 2 * p.1 < 2 * xm + δ then 2
  else 3

/-- Vertical sub-box row index in `{0, 1}` (doubled coordinates). -/
def subBoxRow (y0 δ : Int) (p : Pt) : Nat :=
  if 2 * p.2 < 2 * y0 + δ then 0 else 1

private theorem subBoxCol_lt (xm δ : Int) (p : Pt) : subBoxCol xm δ p < 4 := by
  unfold subBoxCol
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem subBoxRow_lt (y0 δ : Int) (p : Pt) : subBoxRow y0 δ p < 2 := by
  unfold subBoxRow
  split <;> omega

/-- Assign a point `p` inside `[xm - δ, xm + δ) × [y0, y0 + δ)` to one of 8
    sub-boxes of side `δ / 2` (using doubled coordinates `2 * p.1`, `2 * p.2`
    so the partition is exact over `Int` for all `δ > 0`, even or odd). -/
def stripSubBox (xm y0 δ : Int) (p : Pt) : Fin 8 :=
  ⟨subBoxCol xm δ p + 4 * subBoxRow y0 δ p, by
    have hc := subBoxCol_lt xm δ p
    have hr := subBoxRow_lt y0 δ p
    omega⟩

private theorem subBoxCol_bounds (xm δ : Int) (p : Pt)
    (hlo : xm - δ ≤ p.1) (hhi : p.1 < xm + δ) :
    2 * xm - 2 * δ + (subBoxCol xm δ p : Int) * δ ≤ 2 * p.1 ∧
    2 * p.1 < 2 * xm - 2 * δ + ((subBoxCol xm δ p : Int) + 1) * δ := by
  unfold subBoxCol
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp; omega

private theorem subBoxRow_bounds (y0 δ : Int) (p : Pt)
    (hlo : y0 ≤ p.2) (hhi : p.2 < y0 + δ) :
    2 * y0 + (subBoxRow y0 δ p : Int) * δ ≤ 2 * p.2 ∧
    2 * p.2 < 2 * y0 + ((subBoxRow y0 δ p : Int) + 1) * δ := by
  unfold subBoxRow
  split
  · simp; omega
  · simp; omega

private theorem same_subBox_coords_close (xm y0 δ : Int) (p q : Pt)
    (hp : InStripBox xm y0 δ p) (hq : InStripBox xm y0 δ q)
    (hsame : stripSubBox xm y0 δ p = stripSubBox xm y0 δ q) :
    -δ < 2 * (p.1 - q.1) ∧ 2 * (p.1 - q.1) < δ ∧
    -δ < 2 * (p.2 - q.2) ∧ 2 * (p.2 - q.2) < δ := by
  unfold InStripBox at hp hq
  have hval : subBoxCol xm δ p + 4 * subBoxRow y0 δ p =
      subBoxCol xm δ q + 4 * subBoxRow y0 δ q := congrArg Fin.val hsame
  have hcp_lt := subBoxCol_lt xm δ p
  have hcq_lt := subBoxCol_lt xm δ q
  have hcol : subBoxCol xm δ p = subBoxCol xm δ q := by omega
  have hrow : subBoxRow y0 δ p = subBoxRow y0 δ q := by omega
  have hpx := subBoxCol_bounds xm δ p hp.1 hp.2.1
  have hqx := subBoxCol_bounds xm δ q hq.1 hq.2.1
  rw [← hcol] at hqx
  have hpy := subBoxRow_bounds y0 δ p hp.2.2.1 hp.2.2.2
  have hqy := subBoxRow_bounds y0 δ q hq.2.2.1 hq.2.2.2
  rw [← hrow] at hqy
  have h1 : ((subBoxCol xm δ p : Int) + 1) * δ = (subBoxCol xm δ p : Int) * δ + δ := by
    rw [Int.add_mul, Int.one_mul]
  have h2 : ((subBoxRow y0 δ p : Int) + 1) * δ = (subBoxRow y0 δ p : Int) * δ + δ := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1] at hpx hqx
  rw [h2] at hpy hqy
  omega

/-- **Sub-Box Diameter Bound:** Any two points in `[xm - δ, xm + δ) × [y0, y0 + δ)`
    that fall in the same one of the 8 sub-boxes have squared distance strictly
    less than `δ^2`. -/
theorem same_subBox_dist2_lt (xm y0 δ : Int) (hδ : 0 < δ) (p q : Pt)
    (hp : InStripBox xm y0 δ p) (hq : InStripBox xm y0 δ q)
    (hsame : stripSubBox xm y0 δ p = stripSubBox xm y0 δ q) :
    dist2 p q < δ * δ := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := same_subBox_coords_close xm y0 δ p q hp hq hsame
  have hsqx : (2 * (p.1 - q.1)) * (2 * (p.1 - q.1)) < δ * δ :=
    sq_lt_sq_of_abs_lt hδ hx1 hx2
  have hsqy : (2 * (p.2 - q.2)) * (2 * (p.2 - q.2)) < δ * δ :=
    sq_lt_sq_of_abs_lt hδ hy1 hy2
  have h4x : (2 * (p.1 - q.1)) * (2 * (p.1 - q.1)) = 4 * ((p.1 - q.1) * (p.1 - q.1)) := by
    have h : ∀ z : Int, (2 * z) * (2 * z) = 4 * (z * z) := fun z => by
      rw [Int.mul_assoc, ← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    exact h (p.1 - q.1)
  have h4y : (2 * (p.2 - q.2)) * (2 * (p.2 - q.2)) = 4 * ((p.2 - q.2) * (p.2 - q.2)) := by
    have h : ∀ z : Int, (2 * z) * (2 * z) = 4 * (z * z) := fun z => by
      rw [Int.mul_assoc, ← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    exact h (p.2 - q.2)
  have hδsq : 0 < δ * δ := Int.mul_pos hδ hδ
  unfold dist2
  omega

/-! ### Finite Pigeonhole Principle for `Fin n` -/

private theorem erase_length_of_mem {β : Type} [DecidableEq β] :
    ∀ (M : List β) (a : β), a ∈ M → (M.erase a).length + 1 = M.length
  | [], _, h => by simp at h
  | b :: tl, a, h => by
      simp only [List.erase]
      by_cases hab : b == a
      · simp [hab]
      · simp only [hab]
        have hne : a ≠ b := by
          intro heq
          subst heq
          simp at hab
        have htl : a ∈ tl := by
          simp only [List.mem_cons] at h
          rcases h with rfl | hmem
          · exact False.elim (hne rfl)
          · exact hmem
        have ih := erase_length_of_mem tl a htl
        simp only [List.length_cons]
        omega

private theorem mem_erase_of_ne {β : Type} [DecidableEq β] :
    ∀ (M : List β) (a x : β), x ≠ a → x ∈ M → x ∈ M.erase a
  | [], _, _, _, h => by simp at h
  | b :: tl, a, x, hne, h => by
      simp only [List.erase]
      by_cases hab : b == a
      · simp only [hab]
        have hba : b = a := beq_iff_eq.mp hab
        simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · exact False.elim (hne hba)
        · exact htl
      · simp only [hab, List.mem_cons] at h ⊢
        rcases h with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase_of_ne tl a x hne htl)

private theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] :
    ∀ (L M : List β), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, M, hnd, hsub => by
      cases hnd with
      | cons hnotmem hndtl =>
        have haM : a ∈ M := hsub a List.mem_cons_self
        have htlsub : ∀ x ∈ tl, x ∈ M.erase a := by
          intro x hx
          have hne : x ≠ a := fun heq => hnotmem x hx heq.symm
          exact mem_erase_of_ne M a x hne (hsub x (List.mem_cons_of_mem a hx))
        have ih := nodup_length_le_of_subset tl (M.erase a) hndtl htlsub
        have helen := erase_length_of_mem M a haM
        simp only [List.length_cons]
        omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (S : List α), S.Nodup → (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) → (S.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: tl, hnd, hinj => by
      cases hnd with
      | cons hnotmem hndtl =>
        refine List.Pairwise.cons ?_
          (nodup_map_of_inj f tl hndtl (fun x hx y hy hxy =>
            hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
        intro y hy heq
        simp only [List.mem_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        have hab := hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) heq
        exact hnotmem b hb hab

/-- **Constant-Size Strip Packing Theorem (8-Box Pigeonhole):**
    Let `S` be a list of pairwise distinct points (`S.Nodup`) all lying inside
    the `2δ × δ` strip rectangle `[xm - δ, xm + δ) × [y0, y0 + δ)` (with `δ > 0`)
    such that every distinct pair `p, q ∈ S` has `dist2 p q ≥ δ^2`.
    Then `S.length ≤ 8`. -/
theorem strip_packing_bound (S : List Pt) (xm y0 δ : Int) (hδ : 0 < δ)
    (hnd : S.Nodup)
    (hbox : ∀ p ∈ S, InStripBox xm y0 δ p)
    (hsep : PairwiseDistGe S (δ * δ)) :
    S.length ≤ 8 := by
  have hinj : ∀ p ∈ S, ∀ q ∈ S, stripSubBox xm y0 δ p = stripSubBox xm y0 δ q → p = q := by
    intro p hp q hq hsame
    by_cases heq : p = q
    · exact heq
    · have hge := hsep p hp q hq heq
      have hlt := same_subBox_dist2_lt xm y0 δ hδ p q (hbox p hp) (hbox q hq) hsame
      omega
  have hmap_nd : (S.map (stripSubBox xm y0 δ)).Nodup :=
    nodup_map_of_inj (stripSubBox xm y0 δ) S hnd hinj
  have hsub : ∀ x ∈ S.map (stripSubBox xm y0 δ), x ∈ List.finRange 8 :=
    fun x _ => List.mem_finRange x
  have hle := nodup_length_le_of_subset (S.map (stripSubBox xm y0 δ)) (List.finRange 8) hmap_nd hsub
  simpa only [List.length_map, List.length_finRange] using hle

end Algorithms.ClosestPairDivideConquer

#print axioms Algorithms.ClosestPairDivideConquer.dist2_symm
#print axioms Algorithms.ClosestPairDivideConquer.dist2_nonneg
#print axioms Algorithms.ClosestPairDivideConquer.divide_conquer_strip_soundness
#print axioms Algorithms.ClosestPairDivideConquer.divide_conquer_merge_correct
#print axioms Algorithms.ClosestPairDivideConquer.same_subBox_dist2_lt
#print axioms Algorithms.ClosestPairDivideConquer.strip_packing_bound
