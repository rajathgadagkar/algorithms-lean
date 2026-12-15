/-
  Theorem 73: Metric k-Center 2-Approximation (Gonzalez Farthest-First Traversal)
  (Teofilo F. Gonzalez, 1985)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.KCenterGonzalez

/-- A finite metric space on `Fin n` with `Nat`-valued distances. -/
structure MetricSpace (n : Nat) where
  dist : Fin n → Fin n → Nat
  dist_self : ∀ u, dist u u = 0
  dist_symm : ∀ u v, dist u v = dist v u
  dist_tri : ∀ u v w, dist u w ≤ dist u v + dist v w

/-- Distance from a vertex `v` to a center list `C` (`min_{c ∈ C} dist v c`). -/
def distToSet {n : Nat} (M : MetricSpace n) (v : Fin n) : List (Fin n) → Nat
  | [] => 0
  | [c] => M.dist v c
  | c :: c' :: cs => Nat.min (M.dist v c) (distToSet M v (c' :: cs))

/-- Element maximizing `f` over a non-empty list. -/
def argmaxList {α : Type} (f : α → Nat) : (l : List α) → l ≠ [] → α
  | [], h => absurd rfl h
  | [x], _ => x
  | x :: y :: rest, _ =>
    let best := argmaxList f (y :: rest) (by simp)
    if f best ≤ f x then x else best

/-- Index of the center in a non-empty list `C` minimizing `M.dist v c`. -/
def closestCenterIdx {n : Nat} (M : MetricSpace n) (v : Fin n) :
    (C : List (Fin n)) → C ≠ [] → Fin C.length
  | [], h => absurd rfl h
  | [_], _ => ⟨0, by simp⟩
  | c :: c' :: cs, _ =>
    let idx := closestCenterIdx M v (c' :: cs) (by simp)
    if M.dist v c ≤ distToSet M v (c' :: cs) then
      ⟨0, by simp⟩
    else
      ⟨idx.val + 1, by simp⟩

theorem finRange_ne_nil {n : Nat} (hn : 0 < n) : List.finRange n ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen
  omega

/-- Point in `Fin n` farthest from the center set `C`. -/
def farthestPoint {n : Nat} (M : MetricSpace n) (hn : 0 < n) (C : List (Fin n)) : Fin n :=
  argmaxList (fun v => distToSet M v C) (List.finRange n) (finRange_ne_nil hn)

/-- Covering radius of a center set `C`: `max_{v ∈ Fin n} min_{c ∈ C} dist v c`. -/
def radius {n : Nat} (M : MetricSpace n) (hn : 0 < n) (C : List (Fin n)) : Nat :=
  distToSet M (farthestPoint M hn C) C

/-- Auxiliary loop for Gonzalez's farthest-first traversal: adds `steps` farthest points. -/
def gonzalezAux {n : Nat} (M : MetricSpace n) (hn : 0 < n) :
    Nat → List (Fin n) → List (Fin n)
  | 0, C => C
  | steps + 1, C =>
    let u := farthestPoint M hn C
    gonzalezAux M hn steps (u :: C)

/-- Gonzalez's farthest-first `k`-center algorithm starting from initial center `c₀`
    (for `k ≥ 1`, returns `k` centers). -/
def gonzalez {n : Nat} (M : MetricSpace n) (hn : 0 < n) (c₀ : Fin n) (k : Nat) : List (Fin n) :=
  gonzalezAux M hn (k - 1) [c₀]

/-- All pairs of elements in `L` at distinct positions are at distance at least `r`. -/
def PairwiseSep {n : Nat} (M : MetricSpace n) (r : Nat) : List (Fin n) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, r ≤ M.dist x y) ∧ PairwiseSep M r xs

/-! ### Part 1: Properties of `distToSet`, `argmaxList`, `radius`, and `closestCenterIdx` -/

theorem distToSet_le_mem {n : Nat} (M : MetricSpace n) (v : Fin n) :
    ∀ (C : List (Fin n)) (c : Fin n), c ∈ C → distToSet M v C ≤ M.dist v c
  | [], _, hc => by contradiction
  | [a], c, hc => by
    simp only [List.mem_singleton] at hc
    subst hc
    exact Nat.le_refl _
  | a :: b :: cs, c, hc => by
    simp only [distToSet]
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (distToSet_le_mem M v (b :: cs) c hrest)

theorem closestCenterIdx_spec {n : Nat} (M : MetricSpace n) (v : Fin n) :
    ∀ (C : List (Fin n)) (hC : C ≠ []),
      M.dist v (C[(closestCenterIdx M v C hC).val]'(closestCenterIdx M v C hC).isLt) =
        distToSet M v C
  | [], hC => absurd rfl hC
  | [_], _ => rfl
  | c :: c' :: cs, _ => by
    have ih := closestCenterIdx_spec M v (c' :: cs) (by simp)
    simp only [closestCenterIdx, distToSet]
    split
    · rename_i hle
      simp only [List.getElem_cons_zero]
      exact (Nat.min_eq_left hle).symm
    · rename_i hgt
      simp only [List.getElem_cons_succ]
      rw [ih]
      exact (Nat.min_eq_right (Nat.le_of_not_le hgt)).symm

theorem distToSet_mono {n : Nat} (M : MetricSpace n) (v : Fin n)
    {C₁ C₂ : List (Fin n)} (h₁ : C₁ ≠ []) (hsub : ∀ c ∈ C₁, c ∈ C₂) :
    distToSet M v C₂ ≤ distToSet M v C₁ := by
  let idx := closestCenterIdx M v C₁ h₁
  have hmem : C₁[idx.val]'idx.isLt ∈ C₁ := List.getElem_mem idx.isLt
  have heq : M.dist v (C₁[idx.val]'idx.isLt) = distToSet M v C₁ :=
    closestCenterIdx_spec M v C₁ h₁
  rw [← heq]
  exact distToSet_le_mem M v C₂ _ (hsub _ hmem)

theorem argmaxList_ge {α : Type} (f : α → Nat) :
    ∀ (l : List α) (hl : l ≠ []) (x : α), x ∈ l → f x ≤ f (argmaxList f l hl)
  | [], hl, _, _ => absurd rfl hl
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
  | a :: b :: rest, _, x, hx => by
    have ih := argmaxList_ge f (b :: rest) (by simp)
    simp only [argmaxList]
    split
    · rename_i hle
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih x hrest) hle
    · rename_i hgt
      rcases List.mem_cons.mp hx with rfl | hrest
      · omega
      · exact ih x hrest

theorem distToSet_le_radius {n : Nat} (M : MetricSpace n) (hn : 0 < n)
    (C : List (Fin n)) (v : Fin n) :
    distToSet M v C ≤ radius M hn C :=
  argmaxList_ge (fun u => distToSet M u C) (List.finRange n) (finRange_ne_nil hn)
    v (List.mem_finRange v)

theorem radius_mono {n : Nat} (M : MetricSpace n) (hn : 0 < n)
    {C₁ C₂ : List (Fin n)} (h₁ : C₁ ≠ []) (hsub : ∀ c ∈ C₁, c ∈ C₂) :
    radius M hn C₂ ≤ radius M hn C₁ := by
  unfold radius
  exact Nat.le_trans
    (distToSet_mono M (farthestPoint M hn C₂) h₁ hsub)
    (distToSet_le_radius M hn C₁ (farthestPoint M hn C₂))

/-! ### Part 2: Gonzalez Separation Invariant -/

theorem gonzalezAux_length {n : Nat} (M : MetricSpace n) (hn : 0 < n) :
    ∀ (steps : Nat) (C : List (Fin n)),
      (gonzalezAux M hn steps C).length = C.length + steps
  | 0, _ => by simp [gonzalezAux]
  | steps + 1, C => by
    simp only [gonzalezAux, gonzalezAux_length, List.length_cons]
    omega

theorem gonzalez_length {n : Nat} (M : MetricSpace n) (hn : 0 < n) (c₀ : Fin n)
    (k : Nat) (hk : 1 ≤ k) :
    (gonzalez M hn c₀ k).length = k := by
  unfold gonzalez
  rw [gonzalezAux_length]
  simp
  omega

theorem gonzalez_ne_nil {n : Nat} (M : MetricSpace n) (hn : 0 < n) (c₀ : Fin n)
    (k : Nat) (hk : 1 ≤ k) :
    gonzalez M hn c₀ k ≠ [] := by
  intro h
  have hlen := gonzalez_length M hn c₀ k hk
  rw [h] at hlen
  simp at hlen
  omega

theorem pairwiseSep_mono {n : Nat} (M : MetricSpace n) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) :
    ∀ (L : List (Fin n)), PairwiseSep M r₂ L → PairwiseSep M r₁ L
  | [], _ => trivial
  | _ :: xs, ⟨hhead, htail⟩ =>
    ⟨fun y hy => Nat.le_trans hle (hhead y hy), pairwiseSep_mono M hle xs htail⟩

theorem pairwiseSep_getElem {n : Nat} (M : MetricSpace n) (r : Nat) :
    ∀ (L : List (Fin n)), PairwiseSep M r L →
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length),
        i < j → r ≤ M.dist (L[i]'hi) (L[j]'hj)
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, ⟨hhead, htail⟩, 0, j + 1, _, hj, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact hhead _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, ⟨_, htail⟩, i + 1, j + 1, hi, hj, hij => by
    simp only [List.getElem_cons_succ]
    exact pairwiseSep_getElem M r xs htail i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

theorem gonzalezAux_sep {n : Nat} (M : MetricSpace n) (hn : 0 < n) :
    ∀ (steps : Nat) (C : List (Fin n)),
      C ≠ [] →
      PairwiseSep M (radius M hn C) C →
      PairwiseSep M (radius M hn (gonzalezAux M hn steps C)) (gonzalezAux M hn steps C)
  | 0, _, _, hsep => hsep
  | steps + 1, C, hne, hsep => by
    simp only [gonzalezAux]
    let u := farthestPoint M hn C
    have hsep_u : PairwiseSep M (radius M hn C) (u :: C) := by
      refine ⟨?_, hsep⟩
      intro y hy
      exact distToSet_le_mem M u C y hy
    have hrad_le : radius M hn (u :: C) ≤ radius M hn C :=
      radius_mono M hn hne (fun c hc => List.mem_cons_of_mem u hc)
    have hsep_next : PairwiseSep M (radius M hn (u :: C)) (u :: C) :=
      pairwiseSep_mono M hrad_le (u :: C) hsep_u
    exact gonzalezAux_sep M hn steps (u :: C) (by simp) hsep_next

/-- (1) Separation Invariant: after `k` steps of Gonzalez's algorithm (`k ≥ 1`),
    let `C = gonzalez M hn c₀ k` and `u = farthestPoint M hn C`. Then all `k + 1`
    points in `u :: C` are pairwise at distance at least `radius M hn C`. -/
theorem gonzalez_separation_invariant {n : Nat} (M : MetricSpace n) (hn : 0 < n)
    (c₀ : Fin n) (k : Nat) :
    let C := gonzalez M hn c₀ k
    let u := farthestPoint M hn C
    PairwiseSep M (radius M hn C) (u :: C) := by
  have hbase : PairwiseSep M (radius M hn [c₀]) [c₀] := by
    simp [PairwiseSep]
  have hC : PairwiseSep M (radius M hn (gonzalez M hn c₀ k)) (gonzalez M hn c₀ k) :=
    gonzalezAux_sep M hn (k - 1) [c₀] (by simp) hbase
  refine ⟨?_, hC⟩
  intro y hy
  exact distToSet_le_mem M (farthestPoint M hn (gonzalez M hn c₀ k)) (gonzalez M hn c₀ k) y hy

/-! ### Part 3: Pigeonhole Principle & 2-Approximation Guarantee -/

/-- Find an element in a list satisfying a boolean predicate, returning its membership. -/
def findPred {α : Type} (p : α → Bool) : (l : List α) → Option { x : α // x ∈ l ∧ p x = true }
  | [] => none
  | x :: xs =>
    if h : p x = true then some ⟨x, List.mem_cons_self .., h⟩
    else
      match findPred p xs with
      | none => none
      | some ⟨y, hy, hp⟩ => some ⟨y, List.mem_cons_of_mem x hy, hp⟩

theorem findPred_none {α : Type} (p : α → Bool) :
    ∀ (l : List α), findPred p l = none → ∀ x ∈ l, p x = false
  | [], _, _, hx => by contradiction
  | x :: xs, h, y, hy => by
    simp only [findPred] at h
    split at h
    · contradiction
    · rename_i hnx
      cases hf : findPred p xs with
      | none =>
        rcases List.mem_cons.mp hy with rfl | hy'
        · cases hpy : p y
          · rfl
          · exact absurd hpy hnx
        · exact findPred_none p xs hf y hy'
      | some val =>
        rw [hf] at h
        contradiction

/-- Finite Pigeonhole Principle: any map `Fin a → Fin b` with `b < a` has two
    distinct indices `i < j` with `f i = f j`. -/
theorem pigeonhole_fin :
    ∀ {a b : Nat} (f : Fin a → Fin b), b < a →
      ∃ i j : Fin a, i.val < j.val ∧ f i = f j
  | a, 0, f, h => Fin.elim0 (f ⟨0, h⟩)
  | a, b + 1, f, h => by
    -- Check whether any index maps to `b`
    match h1 : findPred (fun i : Fin a => decide ((f i).val == b)) (List.finRange a) with
    | none =>
      have hlt : ∀ i : Fin a, (f i).val < b := by
        intro i
        have hfalse := findPred_none _ _ h1 i (List.mem_finRange i)
        have hne : (f i).val ≠ b := by
          intro heq
          simp [heq] at hfalse
        have his := (f i).isLt
        omega
      let g : Fin a → Fin b := fun i => ⟨(f i).val, hlt i⟩
      have ⟨i, j, hij, hfeq⟩ := pigeonhole_fin g (by omega)
      refine ⟨i, j, hij, Fin.ext ?_⟩
      simpa [g] using congrArg Fin.val hfeq
    | some ⟨p, _, hp⟩ =>
      have hfp : (f p).val = b := by
        simp at hp
        exact hp
      -- Check whether a second index `q ≠ p` also maps to `b`
      match h2 : findPred (fun q : Fin a => decide (q ≠ p ∧ (f q).val == b)) (List.finRange a) with
      | some ⟨q, _, hq⟩ =>
        have ⟨hqp, hfq⟩ : q ≠ p ∧ (f q).val = b := by
          simp at hq
          exact hq
        have hfeq : f p = f q := Fin.ext (by omega)
        by_cases hlt : p.val < q.val
        · exact ⟨p, q, hlt, hfeq⟩
        · have hgt : q.val < p.val := by
            have hne : q.val ≠ p.val := fun he => hqp (Fin.ext he)
            omega
          exact ⟨q, p, hgt, hfeq.symm⟩
      | none =>
        have hother : ∀ q : Fin a, q ≠ p → (f q).val < b := by
          intro q hqp
          have hfalse := findPred_none _ _ h2 q (List.mem_finRange q)
          have hne : (f q).val ≠ b := by
            intro heq
            simp [hqp, heq] at hfalse
          have his := (f q).isLt
          omega
        -- Skip index `p` to obtain an injection `skip : Fin (a - 1) → Fin a`
        let skip : Fin (a - 1) → Fin a := fun x =>
          if hxp : x.val < p.val then ⟨x.val, by omega⟩
          else ⟨x.val + 1, by omega⟩
        have hskip_ne : ∀ x : Fin (a - 1), skip x ≠ p := by
          intro x heq
          have hv := congrArg Fin.val heq
          dsimp [skip] at hv
          split at hv <;> simp at hv <;> omega
        have hskip_mono : ∀ x y : Fin (a - 1), x.val < y.val → (skip x).val < (skip y).val := by
          intro x y hxy
          dsimp [skip]
          split <;> split <;> simp <;> omega
        let g : Fin (a - 1) → Fin b := fun x => ⟨(f (skip x)).val, hother (skip x) (hskip_ne x)⟩
        have ⟨x, y, hxy, hgeq⟩ := pigeonhole_fin g (by omega)
        refine ⟨skip x, skip y, hskip_mono x y hxy, Fin.ext ?_⟩
        simpa [g] using congrArg Fin.val hgeq

/-- (2) Metric k-Center 2-Approximation Theorem (Gonzalez 1985):
    For any `k ≥ 1`, any initial center `c₀`, and ANY non-empty center set `OPT`
    with `OPT.length ≤ k`, Gonzalez's farthest-first algorithm achieves
    `radius M hn (gonzalez M hn c₀ k) ≤ 2 * radius M hn OPT`. -/
theorem gonzalez_2_approx {n : Nat} (M : MetricSpace n) (hn : 0 < n)
    (c₀ : Fin n) (k : Nat) (hk : 1 ≤ k)
    (OPT : List (Fin n)) (hOPT_ne : OPT ≠ []) (hOPT_len : OPT.length ≤ k) :
    radius M hn (gonzalez M hn c₀ k) ≤ 2 * radius M hn OPT := by
  let C := gonzalez M hn c₀ k
  let u := farthestPoint M hn C
  let L := u :: C
  have hL_len : L.length = k + 1 := by
    show (u :: C).length = k + 1
    rw [List.length_cons, gonzalez_length M hn c₀ k hk]
  have hsep : PairwiseSep M (radius M hn C) L :=
    gonzalez_separation_invariant M hn c₀ k
  -- Map each of the `k + 1` points in `L` to its closest center index in `OPT`
  let assign : Fin L.length → Fin OPT.length := fun i =>
    closestCenterIdx M (L[i.val]'i.isLt) OPT hOPT_ne
  have hlt_len : OPT.length < L.length := by omega
  have ⟨i, j, hij, hsame⟩ := pigeonhole_fin assign hlt_len
  let p := L[i.val]'i.isLt
  let q := L[j.val]'j.isLt
  let idx := assign i
  let c := OPT[idx.val]'idx.isLt
  have hsep_pq : radius M hn C ≤ M.dist p q :=
    pairwiseSep_getElem M (radius M hn C) L hsep i.val j.val i.isLt j.isLt hij
  have hp_c : M.dist p c = distToSet M p OPT :=
    closestCenterIdx_spec M p OPT hOPT_ne
  have hq_c : M.dist q c = distToSet M q OPT := by
    have hspec := closestCenterIdx_spec M q OPT hOPT_ne
    have hidx : assign j = idx := hsame.symm
    have hval : (closestCenterIdx M q OPT hOPT_ne).val = idx.val :=
      congrArg Fin.val hidx
    simpa [c, hval] using hspec
  have htri : M.dist p q ≤ M.dist p c + M.dist c q := M.dist_tri p c q
  have hsym : M.dist c q = M.dist q c := M.dist_symm c q
  have hp_rad : distToSet M p OPT ≤ radius M hn OPT := distToSet_le_radius M hn OPT p
  have hq_rad : distToSet M q OPT ≤ radius M hn OPT := distToSet_le_radius M hn OPT q
  change radius M hn C ≤ 2 * radius M hn OPT
  omega

end Algorithms.KCenterGonzalez

#print axioms Algorithms.KCenterGonzalez.gonzalez_length
#print axioms Algorithms.KCenterGonzalez.gonzalez_separation_invariant
#print axioms Algorithms.KCenterGonzalez.pigeonhole_fin
#print axioms Algorithms.KCenterGonzalez.gonzalez_2_approx
