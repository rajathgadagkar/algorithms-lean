namespace Algorithms.MatrixChainMultiplication

/-- Binary parenthesization tree for a chain of matrices. -/
inductive ParenTree where
  | leaf (i : Nat) : ParenTree
  | node (left right : ParenTree) : ParenTree

/-- Leftmost matrix index covered by a parenthesization tree. -/
def leftIdx : ParenTree → Nat
  | .leaf i => i
  | .node l _ => leftIdx l

/-- Rightmost matrix index covered by a parenthesization tree. -/
def rightIdx : ParenTree → Nat
  | .leaf i => i
  | .node _ r => rightIdx r

/--
`Covers t i j` holds when `t` is a valid parenthesization of matrices `i .. j` (with `i ≤ j`),
where matrix `k` has dimensions `dim k × dim (k + 1)`.
-/
inductive Covers : ParenTree → Nat → Nat → Prop where
  | leaf (i : Nat) : Covers (.leaf i) i i
  | node {l r : ParenTree} {i k j : Nat} :
      i ≤ k → k < j → Covers l i k → Covers r (k + 1) j → Covers (.node l r) i j

theorem Covers.le {t : ParenTree} {i j : Nat} (h : Covers t i j) : i ≤ j := by
  induction h with
  | leaf _ => exact Nat.le_refl _
  | node hik hkj _ _ => omega

theorem Covers.leftIdx_eq {t : ParenTree} {i j : Nat} (h : Covers t i j) : leftIdx t = i := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ _ ihl _ => exact ihl

theorem Covers.rightIdx_eq {t : ParenTree} {i j : Nat} (h : Covers t i j) : rightIdx t = j := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ _ _ ihr => exact ihr

/-- Scalar multiplication cost of evaluating a parenthesization tree under dimension function `dim`. -/
def treeCost (dim : Nat → Nat) : ParenTree → Nat
  | .leaf _ => 0
  | .node l r =>
      treeCost dim l + treeCost dim r +
      dim (leftIdx l) * dim (rightIdx l + 1) * dim (rightIdx r + 1)

/-- Minimum of `f off` over `0 ≤ off ≤ m`. -/
def minOverRange : (m : Nat) → ((off : Nat) → off ≤ m → Nat) → Nat
  | 0, f => f 0 (Nat.le_refl 0)
  | m + 1, f =>
      Nat.min (minOverRange m (fun off h => f off (Nat.le_succ_of_le h))) (f (m + 1) (Nat.le_refl _))

/-- Tree of minimum `treeCost` among `f off` for `0 ≤ off ≤ m`. -/
def bestTreeOverRange (dim : Nat → Nat) :
    (m : Nat) → ((off : Nat) → off ≤ m → ParenTree) → ParenTree
  | 0, f => f 0 (Nat.le_refl 0)
  | m + 1, f =>
      let prev := bestTreeOverRange dim m (fun off h => f off (Nat.le_succ_of_le h))
      let cand := f (m + 1) (Nat.le_refl _)
      if treeCost dim prev ≤ treeCost dim cand then prev else cand

theorem minOverRange_le :
    ∀ (m : Nat) (f : (off : Nat) → off ≤ m → Nat) (off : Nat) (h : off ≤ m),
      minOverRange m f ≤ f off h
  | 0, f, off, h => by
      have h0 : off = 0 := by omega
      subst h0
      exact Nat.le_refl _
  | m + 1, f, off, h => by
      simp only [minOverRange]
      by_cases hlast : off = m + 1
      · subst hlast
        exact Nat.min_le_right _ _
      · have hle : off ≤ m := by omega
        exact Nat.le_trans (Nat.min_le_left _ _)
          (minOverRange_le m (fun o ho => f o (Nat.le_succ_of_le ho)) off hle)

theorem minOverRange_congr :
    ∀ (m : Nat) (f g : (off : Nat) → off ≤ m → Nat),
      (∀ off h, f off h = g off h) →
      minOverRange m f = minOverRange m g
  | 0, f, g, hfg => hfg 0 (Nat.le_refl 0)
  | m + 1, f, g, hfg => by
      simp only [minOverRange]
      rw [minOverRange_congr m _ _ (fun off h => hfg off (Nat.le_succ_of_le h)),
          hfg (m + 1) (Nat.le_refl _)]

theorem bestTreeOverRange_cost (dim : Nat → Nat) :
    ∀ (m : Nat) (f : (off : Nat) → off ≤ m → ParenTree),
      treeCost dim (bestTreeOverRange dim m f) =
      minOverRange m (fun off h => treeCost dim (f off h))
  | 0, f => rfl
  | m + 1, f => by
      simp only [bestTreeOverRange, minOverRange]
      have ih := bestTreeOverRange_cost dim m (fun off h => f off (Nat.le_succ_of_le h))
      split
      · rename_i hle
        rw [ih] at hle ⊢
        exact (Nat.min_eq_left hle).symm
      · rename_i hgt
        rw [ih] at hgt
        exact (Nat.min_eq_right (Nat.le_of_not_le hgt)).symm

theorem bestTreeOverRange_covers (dim : Nat → Nat) (i j : Nat) :
    ∀ (m : Nat) (f : (off : Nat) → off ≤ m → ParenTree),
      (∀ off h, Covers (f off h) i j) →
      Covers (bestTreeOverRange dim m f) i j
  | 0, f, hcov => hcov 0 (Nat.le_refl 0)
  | m + 1, f, hcov => by
      simp only [bestTreeOverRange]
      split
      · exact bestTreeOverRange_covers dim i j m _ (fun off h => hcov off (Nat.le_succ_of_le h))
      · exact hcov (m + 1) (Nat.le_refl _)

/-- Interval DP recurrence for the minimum scalar multiplications of matrices `i .. j`. -/
def mcmCost (dim : Nat → Nat) (i j : Nat) : Nat :=
  if h : i < j then
    minOverRange (j - i - 1) (fun off hoff =>
      let k := i + off
      have : k - i < j - i := by omega
      have : j - (k + 1) < j - i := by omega
      mcmCost dim i k + mcmCost dim (k + 1) j + dim i * dim (k + 1) * dim (j + 1))
  else
    0
termination_by j - i

/-- Interval DP witness tree achieving `mcmCost dim i j`. -/
def mcmTree (dim : Nat → Nat) (i j : Nat) : ParenTree :=
  if h : i < j then
    bestTreeOverRange dim (j - i - 1) (fun off hoff =>
      let k := i + off
      have : k - i < j - i := by omega
      have : j - (k + 1) < j - i := by omega
      .node (mcmTree dim i k) (mcmTree dim (k + 1) j))
  else
    .leaf i
termination_by j - i

/-- `mcmTree dim i j` is a valid parenthesization covering `[i, j]` whenever `i ≤ j`. -/
theorem mcmTree_covers (dim : Nat → Nat) :
    ∀ (d i j : Nat), j - i = d → i ≤ j → Covers (mcmTree dim i j) i j := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hij
    rw [mcmTree.eq_def]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      apply bestTreeOverRange_covers dim i j (j - i - 1)
      intro off hoff
      have hik : i ≤ i + off := by omega
      have hkj : i + off < j := by omega
      have hl := ih ((i + off) - i) (by omega) i (i + off) rfl hik
      have hr := ih (j - (i + off + 1)) (by omega) (i + off + 1) j rfl (by omega)
      exact Covers.node hik hkj hl hr
    · simp only [hlt, ↓reduceDIte]
      have heq : i = j := by omega
      subst heq
      exact Covers.leaf i

/-- Validity of `mcmTree dim i j` for any `i ≤ j`. -/
theorem mcmTree_valid (dim : Nat → Nat) {i j : Nat} (hij : i ≤ j) :
    Covers (mcmTree dim i j) i j :=
  mcmTree_covers dim (j - i) i j rfl hij

/-- Cost Exactness: `treeCost dim (mcmTree dim i j) = mcmCost dim i j` whenever `i ≤ j`. -/
theorem mcmTree_cost_aux (dim : Nat → Nat) :
    ∀ (d i j : Nat), j - i = d → i ≤ j → treeCost dim (mcmTree dim i j) = mcmCost dim i j := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hij
    rw [mcmTree.eq_def, mcmCost.eq_def]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      rw [bestTreeOverRange_cost]
      apply minOverRange_congr
      intro off hoff
      have hik : i ≤ i + off := by omega
      have hkj : i + off < j := by omega
      have hl_cov : Covers (mcmTree dim i (i + off)) i (i + off) :=
        mcmTree_valid dim hik
      have hr_cov : Covers (mcmTree dim (i + off + 1) j) (i + off + 1) j :=
        mcmTree_valid dim (by omega)
      have hl_cost := ih ((i + off) - i) (by omega) i (i + off) rfl hik
      have hr_cost := ih (j - (i + off + 1)) (by omega) (i + off + 1) j rfl (by omega)
      simp only [treeCost, hl_cov.leftIdx_eq, hl_cov.rightIdx_eq, hr_cov.rightIdx_eq,
        hl_cost, hr_cost]
    · simp only [hlt, ↓reduceDIte, treeCost]

/-- `mcmTree dim i j` achieves exact cost `mcmCost dim i j`. -/
theorem mcmTree_cost (dim : Nat → Nat) {i j : Nat} (hij : i ≤ j) :
    treeCost dim (mcmTree dim i j) = mcmCost dim i j :=
  mcmTree_cost_aux dim (j - i) i j rfl hij

/-- Global Optimality: `mcmCost dim i j` lower-bounds `treeCost dim t` for EVERY valid tree `t` of `[i, j]`. -/
theorem mcmCost_optimal (dim : Nat → Nat) {t : ParenTree} {i j : Nat}
    (hcov : Covers t i j) :
    mcmCost dim i j ≤ treeCost dim t := by
  induction hcov with
  | leaf i =>
    rw [mcmCost.eq_def]
    simp [treeCost]
  | @node l r i k j hik hkj hl hr ihl ihr =>
    have hlt : i < j := by omega
    rw [mcmCost.eq_def]
    simp only [hlt, ↓reduceDIte]
    have hoff : k - i ≤ j - i - 1 := by omega
    have hmin := minOverRange_le (j - i - 1)
      (fun off _ =>
        let split := i + off
        mcmCost dim i split + mcmCost dim (split + 1) j +
        dim i * dim (split + 1) * dim (j + 1))
      (k - i) hoff
    have hsplit : i + (k - i) = k := by omega
    simp only [hsplit] at hmin
    simp only [treeCost, hl.leftIdx_eq, hl.rightIdx_eq, hr.rightIdx_eq]
    omega

end Algorithms.MatrixChainMultiplication

#print axioms Algorithms.MatrixChainMultiplication.mcmTree_valid
#print axioms Algorithms.MatrixChainMultiplication.mcmTree_cost
#print axioms Algorithms.MatrixChainMultiplication.mcmCost_optimal
