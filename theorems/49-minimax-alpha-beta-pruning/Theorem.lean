/-
  Theorem 49: Minimax Game Trees & Alpha-Beta Pruning Equivalence
  (Knuth–Moore 1975)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.MinimaxAlphaBeta

/-- A finite two-player zero-sum game tree with integer leaf payoffs and
    non-empty branching at internal nodes. -/
inductive GameTree where
  | leaf (v : Int) : GameTree
  | node (first : GameTree) (rest : List GameTree) : GameTree

/-! ### Exact Minimax Evaluation and Leaf Bounds -/

mutual
  /-- Exact minimax evaluation of a game tree (`isMax = true` for MAX node, `false` for MIN node). -/
  def minimaxEval (isMax : Bool) : GameTree → Int
    | .leaf v => v
    | .node first rest =>
      minimaxList isMax (minimaxEval (!isMax) first) rest

  /-- Fold exact minimax over remaining sibling subtrees. -/
  def minimaxList (isMax : Bool) (acc : Int) : List GameTree → Int
    | [] => acc
    | t :: ts =>
      let v := minimaxEval (!isMax) t
      let acc' := if isMax then max acc v else min acc v
      minimaxList isMax acc' ts
end

/-- Root minimax value (MAX to move at the root). -/
def minimax (t : GameTree) : Int :=
  minimaxEval true t

mutual
  /-- Minimum leaf payoff in a game tree. -/
  def minLeaf : GameTree → Int
    | .leaf v => v
    | .node first rest => minLeafList (minLeaf first) rest

  def minLeafList (acc : Int) : List GameTree → Int
    | [] => acc
    | t :: ts => minLeafList (min acc (minLeaf t)) ts
end

mutual
  /-- Maximum leaf payoff in a game tree. -/
  def maxLeaf : GameTree → Int
    | .leaf v => v
    | .node first rest => maxLeafList (maxLeaf first) rest

  def maxLeafList (acc : Int) : List GameTree → Int
    | [] => acc
    | t :: ts => maxLeafList (max acc (maxLeaf t)) ts
end

/-! ### Fail-Soft Alpha-Beta Pruning -/

mutual
  /-- Fail-soft Alpha-Beta search with window `(α, β)`. -/
  def alphaBetaEval (isMax : Bool) (α β : Int) : GameTree → Int
    | .leaf v => v
    | .node first rest =>
      let v := alphaBetaEval (!isMax) α β first
      if isMax then
        if β ≤ v then v
        else alphaBetaMaxLoop (max α v) β v rest
      else
        if v ≤ α then v
        else alphaBetaMinLoop α (min β v) v rest

  /-- MAX-node sibling loop with beta cutoff (`β ≤ v'`). -/
  def alphaBetaMaxLoop (α β v : Int) : List GameTree → Int
    | [] => v
    | t :: ts =>
      let vt := alphaBetaEval false α β t
      let v' := max v vt
      if β ≤ v' then v'
      else alphaBetaMaxLoop (max α v') β v' ts

  /-- MIN-node sibling loop with alpha cutoff (`v' ≤ α`). -/
  def alphaBetaMinLoop (α β v : Int) : List GameTree → Int
    | [] => v
    | t :: ts =>
      let vt := alphaBetaEval true α β t
      let v' := min v vt
      if v' ≤ α then v'
      else alphaBetaMinLoop α (min β v') v' ts
end

/-- Root Alpha-Beta search (MAX to move at the root). -/
def alphaBeta (α β : Int) (t : GameTree) : Int :=
  alphaBetaEval true α β t

/-! ### Knuth–Moore Specification Relation -/

/-- The Knuth–Moore Alpha-Beta specification:
    - fail-low: `m ≤ α → r ≤ α`
    - exact: `α < m ∧ m < β → r = m`
    - fail-high: `β ≤ m → β ≤ r` -/
def ABSpec (α β m r : Int) : Prop :=
  (m ≤ α → r ≤ α) ∧
  (α < m ∧ m < β → r = m) ∧
  (β ≤ m → β ≤ r)

/-! ### Monotonicity of `minimaxList` -/

private theorem minimaxList_max_ge (acc : Int) (ts : List GameTree) :
    acc ≤ minimaxList true acc ts := by
  induction ts generalizing acc with
  | nil => exact Int.le_refl acc
  | cons t rest ih =>
    simp only [minimaxList, ↓reduceIte]
    exact Int.le_trans (Int.le_max_left _ _) (ih _)

private theorem minimaxList_min_le (acc : Int) (ts : List GameTree) :
    minimaxList false acc ts ≤ acc := by
  induction ts generalizing acc with
  | nil => exact Int.le_refl acc
  | cons t rest ih =>
    simp only [minimaxList, Bool.false_eq_true, ↓reduceIte]
    exact Int.le_trans (ih _) (Int.min_le_left _ _)

/-! ### Core Step Lemmas for MAX and MIN Nodes -/

/-- One step of a MAX node preserves `ABSpec α₀ β`. -/
private theorem abSpec_max_step {α₀ β m_acc v mx vx : Int}
    (_hlt : α₀ < β) (hvlt : v < β)
    (hacc : ABSpec α₀ β m_acc v)
    (hx : ABSpec (max α₀ v) β mx vx) :
    ABSpec α₀ β (max m_acc mx) (max v vx) := by
  rcases hacc with ⟨hacc_lo, hacc_ex, hacc_hi⟩
  rcases hx with ⟨hx_lo, hx_ex, hx_hi⟩
  have hm_lt_beta : m_acc < β := by
    by_cases hge : β ≤ m_acc
    · have h2 : β ≤ v := hacc_hi hge
      omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · -- Fail-low: `max m_acc mx ≤ α₀`
    intro hle
    have hm_le : m_acc ≤ α₀ := by omega
    have hmx_le : mx ≤ α₀ := by omega
    have hv_le : v ≤ α₀ := hacc_lo hm_le
    have hmx_le_max : mx ≤ max α₀ v := by omega
    have hvx_le : vx ≤ max α₀ v := hx_lo hmx_le_max
    omega
  · -- Exact: `α₀ < max m_acc mx ∧ max m_acc mx < β`
    intro ⟨hlo, hhi⟩
    have hmx_lt : mx < β := by omega
    by_cases hm_le : m_acc ≤ α₀
    · have hv_le : v ≤ α₀ := hacc_lo hm_le
      have hmx_gt : α₀ < mx := by omega
      have hvx_eq : vx = mx := hx_ex ⟨by omega, hmx_lt⟩
      omega
    · have hm_gt : α₀ < m_acc := by omega
      have hv_eq : v = m_acc := hacc_ex ⟨hm_gt, hm_lt_beta⟩
      by_cases hmx_le : mx ≤ m_acc
      · have hvx_le : vx ≤ max α₀ v := hx_lo (by omega)
        omega
      · have hmx_gt : max α₀ v < mx := by omega
        have hvx_eq : vx = mx := hx_ex ⟨hmx_gt, hmx_lt⟩
        omega
  · -- Fail-high: `β ≤ max m_acc mx`
    intro hge
    have hmx_ge : β ≤ mx := by omega
    have hvx_ge : β ≤ vx := hx_hi hmx_ge
    omega

/-- Beta cutoff at a MAX node: if `β ≤ v` and `ABSpec α₀ β m_acc v`, then `ABSpec α₀ β m_final v`
    for any `m_final ≥ m_acc`. -/
private theorem abSpec_max_cutoff {α₀ β m_acc m_final v : Int}
    (hlt : α₀ < β) (hvge : β ≤ v) (hmle : m_acc ≤ m_final)
    (hacc : ABSpec α₀ β m_acc v) :
    ABSpec α₀ β m_final v := by
  rcases hacc with ⟨hacc_lo, hacc_ex, _⟩
  have hm_ge : β ≤ m_acc := by
    by_cases h1 : m_acc < β
    · by_cases hle : m_acc ≤ α₀
      · have := hacc_lo hle; omega
      · have := hacc_ex ⟨by omega, h1⟩; omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; omega
  · intro ⟨_, h⟩; omega
  · intro _; exact hvge

/-- One step of a MIN node preserves `ABSpec α β₀`. -/
private theorem abSpec_min_step {α β₀ m_acc v mx vx : Int}
    (_hlt : α < β₀) (hvgt : α < v)
    (hacc : ABSpec α β₀ m_acc v)
    (hx : ABSpec α (min β₀ v) mx vx) :
    ABSpec α β₀ (min m_acc mx) (min v vx) := by
  rcases hacc with ⟨hacc_lo, hacc_ex, hacc_hi⟩
  rcases hx with ⟨hx_lo, hx_ex, hx_hi⟩
  have hm_gt_alpha : α < m_acc := by
    by_cases hle : m_acc ≤ α
    · have h2 : v ≤ α := hacc_lo hle
      omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · -- Fail-low: `min m_acc mx ≤ α`
    intro hle
    have hmx_le : mx ≤ α := by omega
    have hvx_le : vx ≤ α := hx_lo hmx_le
    omega
  · -- Exact: `α < min m_acc mx ∧ min m_acc mx < β₀`
    intro ⟨hlo, hhi⟩
    have hmx_gt : α < mx := by omega
    by_cases hm_ge : β₀ ≤ m_acc
    · have hv_ge : β₀ ≤ v := hacc_hi hm_ge
      have hmx_lt : mx < min β₀ v := by omega
      have hvx_eq : vx = mx := hx_ex ⟨hmx_gt, hmx_lt⟩
      omega
    · have hm_lt : m_acc < β₀ := by omega
      have hv_eq : v = m_acc := hacc_ex ⟨hm_gt_alpha, hm_lt⟩
      by_cases hmx_ge : m_acc ≤ mx
      · have hvx_ge : min β₀ v ≤ vx := hx_hi (by omega)
        omega
      · have hmx_lt : mx < min β₀ v := by omega
        have hvx_eq : vx = mx := hx_ex ⟨hmx_gt, hmx_lt⟩
        omega
  · -- Fail-high: `β₀ ≤ min m_acc mx`
    intro hge
    have hm_ge : β₀ ≤ m_acc := by omega
    have hmx_ge : β₀ ≤ mx := by omega
    have hv_ge : β₀ ≤ v := hacc_hi hm_ge
    have hmx_ge_min : min β₀ v ≤ mx := by omega
    have hvx_ge : min β₀ v ≤ vx := hx_hi hmx_ge_min
    omega

/-- Alpha cutoff at a MIN node: if `v ≤ α` and `ABSpec α β₀ m_acc v`, then `ABSpec α β₀ m_final v`
    for any `m_final ≤ m_acc`. -/
private theorem abSpec_min_cutoff {α β₀ m_acc m_final v : Int}
    (hlt : α < β₀) (hvle : v ≤ α) (hmle : m_final ≤ m_acc)
    (hacc : ABSpec α β₀ m_acc v) :
    ABSpec α β₀ m_final v := by
  rcases hacc with ⟨_, hacc_ex, hacc_hi⟩
  have hm_le : m_acc ≤ α := by
    by_cases h1 : α < m_acc
    · by_cases hge : β₀ ≤ m_acc
      · have := hacc_hi hge; omega
      · have := hacc_ex ⟨h1, by omega⟩; omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro _; exact hvle
  · intro ⟨h, _⟩; omega
  · intro h; omega

/-! ### Part 1: Knuth–Moore Alpha-Beta Specification Theorem -/

mutual
  /-- Knuth–Moore specification for `alphaBetaEval`. -/
  theorem alphaBetaEval_spec (isMax : Bool) (t : GameTree) (α β : Int) (hlt : α < β) :
      ABSpec α β (minimaxEval isMax t) (alphaBetaEval isMax α β t) := by
    cases t with
    | leaf v =>
      unfold minimaxEval alphaBetaEval ABSpec
      exact ⟨fun h => h, fun _ => rfl, fun h => h⟩
    | node first rest =>
      cases isMax with
      | true =>
        have hfirst := alphaBetaEval_spec false first α β hlt
        simp only [minimaxEval, alphaBetaEval, Bool.not_true, ↓reduceIte]
        by_cases hcut : β ≤ alphaBetaEval false α β first
        · simp only [hcut, ↓reduceIte]
          exact abSpec_max_cutoff hlt hcut (minimaxList_max_ge _ rest) hfirst
        · simp only [hcut, ↓reduceIte]
          exact alphaBetaMaxLoop_spec rest α β (minimaxEval false first)
            (alphaBetaEval false α β first) hlt (by omega) hfirst
      | false =>
        have hfirst := alphaBetaEval_spec true first α β hlt
        simp only [minimaxEval, alphaBetaEval, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hcut : alphaBetaEval true α β first ≤ α
        · simp only [hcut, ↓reduceIte]
          exact abSpec_min_cutoff hlt hcut (minimaxList_min_le _ rest) hfirst
        · simp only [hcut, ↓reduceIte]
          exact alphaBetaMinLoop_spec rest α β (minimaxEval true first)
            (alphaBetaEval true α β first) hlt (by omega) hfirst

  /-- Knuth–Moore specification for the MAX-node sibling loop. -/
  theorem alphaBetaMaxLoop_spec (ts : List GameTree) (α₀ β m_acc v : Int)
      (hlt : α₀ < β) (hvlt : v < β) (hacc : ABSpec α₀ β m_acc v) :
      ABSpec α₀ β (minimaxList true m_acc ts) (alphaBetaMaxLoop (max α₀ v) β v ts) := by
    cases ts with
    | nil =>
      simp only [minimaxList, alphaBetaMaxLoop]
      exact hacc
    | cons t rest =>
      simp only [minimaxList, alphaBetaMaxLoop, ↓reduceIte]
      have hα_lt : max α₀ v < β := by omega
      have ht := alphaBetaEval_spec false t (max α₀ v) β hα_lt
      have hstep := abSpec_max_step hlt hvlt hacc ht
      by_cases hcut : β ≤ max v (alphaBetaEval false (max α₀ v) β t)
      · simp only [hcut, ↓reduceIte]
        exact abSpec_max_cutoff hlt hcut (minimaxList_max_ge _ rest) hstep
      · simp only [hcut, ↓reduceIte]
        have hmax_assoc : max (max α₀ v) (max v (alphaBetaEval false (max α₀ v) β t)) =
            max α₀ (max v (alphaBetaEval false (max α₀ v) β t)) := by omega
        rw [hmax_assoc]
        exact alphaBetaMaxLoop_spec rest α₀ β
          (max m_acc (minimaxEval false t))
          (max v (alphaBetaEval false (max α₀ v) β t))
          hlt (by omega) hstep

  /-- Knuth–Moore specification for the MIN-node sibling loop. -/
  theorem alphaBetaMinLoop_spec (ts : List GameTree) (α β₀ m_acc v : Int)
      (hlt : α < β₀) (hvgt : α < v) (hacc : ABSpec α β₀ m_acc v) :
      ABSpec α β₀ (minimaxList false m_acc ts) (alphaBetaMinLoop α (min β₀ v) v ts) := by
    cases ts with
    | nil =>
      simp only [minimaxList, alphaBetaMinLoop]
      exact hacc
    | cons t rest =>
      simp only [minimaxList, alphaBetaMinLoop, Bool.false_eq_true, ↓reduceIte]
      have hβ_gt : α < min β₀ v := by omega
      have ht := alphaBetaEval_spec true t α (min β₀ v) hβ_gt
      have hstep := abSpec_min_step hlt hvgt hacc ht
      by_cases hcut : min v (alphaBetaEval true α (min β₀ v) t) ≤ α
      · simp only [hcut, ↓reduceIte]
        exact abSpec_min_cutoff hlt hcut (minimaxList_min_le _ rest) hstep
      · simp only [hcut, ↓reduceIte]
        have hmin_assoc : min (min β₀ v) (min v (alphaBetaEval true α (min β₀ v) t)) =
            min β₀ (min v (alphaBetaEval true α (min β₀ v) t)) := by omega
        rw [hmin_assoc]
        exact alphaBetaMinLoop_spec rest α β₀
          (min m_acc (minimaxEval true t))
          (min v (alphaBetaEval true α (min β₀ v) t))
          hlt (by omega) hstep
end

/-- **Knuth–Moore Alpha-Beta Specification Theorem (1975):**
    For any game tree `t` and window `α < β`:
    - Fail-low: `minimax t ≤ α → alphaBeta α β t ≤ α`
    - Exact: `α < minimax t ∧ minimax t < β → alphaBeta α β t = minimax t`
    - Fail-high: `β ≤ minimax t → β ≤ alphaBeta α β t` -/
theorem knuth_moore_alpha_beta_spec (t : GameTree) (α β : Int) (hlt : α < β) :
    (minimax t ≤ α → alphaBeta α β t ≤ α) ∧
    (α < minimax t ∧ minimax t < β → alphaBeta α β t = minimax t) ∧
    (β ≤ minimax t → β ≤ alphaBeta α β t) :=
  alphaBetaEval_spec true t α β hlt

/-! ### Part 2: Leaf Bounds and Full Root Equivalence -/

mutual
  theorem minLeaf_le_minimaxEval (isMax : Bool) (t : GameTree) :
      minLeaf t ≤ minimaxEval isMax t := by
    cases t with
    | leaf v => exact Int.le_refl v
    | node first rest =>
      simp only [minLeaf, minimaxEval]
      exact minLeafList_le_minimaxList isMax (minLeaf first) (minimaxEval (!isMax) first) rest
        (minLeaf_le_minimaxEval (!isMax) first)

  theorem minLeafList_le_minimaxList (isMax : Bool) (accMin accVal : Int) (ts : List GameTree)
      (hle : accMin ≤ accVal) :
      minLeafList accMin ts ≤ minimaxList isMax accVal ts := by
    cases ts with
    | nil => exact hle
    | cons t rest =>
      simp only [minLeafList, minimaxList]
      have ht := minLeaf_le_minimaxEval (!isMax) t
      cases isMax with
      | true =>
        simp only [↓reduceIte]
        exact minLeafList_le_minimaxList true _ _ rest (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact minLeafList_le_minimaxList false _ _ rest (by omega)
end

mutual
  theorem minimaxEval_le_maxLeaf (isMax : Bool) (t : GameTree) :
      minimaxEval isMax t ≤ maxLeaf t := by
    cases t with
    | leaf v => exact Int.le_refl v
    | node first rest =>
      simp only [maxLeaf, minimaxEval]
      exact minimaxList_le_maxLeafList isMax (minimaxEval (!isMax) first) (maxLeaf first) rest
        (minimaxEval_le_maxLeaf (!isMax) first)

  theorem minimaxList_le_maxLeafList (isMax : Bool) (accVal accMax : Int) (ts : List GameTree)
      (hle : accVal ≤ accMax) :
      minimaxList isMax accVal ts ≤ maxLeafList accMax ts := by
    cases ts with
    | nil => exact hle
    | cons t rest =>
      simp only [maxLeafList, minimaxList]
      have ht := minimaxEval_le_maxLeaf (!isMax) t
      cases isMax with
      | true =>
        simp only [↓reduceIte]
        exact minimaxList_le_maxLeafList true _ _ rest (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact minimaxList_le_maxLeafList false _ _ rest (by omega)
end

/-- **Full Root Equivalence:** Whenever the initial window `(α, β)` strictly encloses
    all leaf payoffs of `t` (`α < minLeaf t` and `maxLeaf t < β`), Alpha-Beta pruning
    returns the exact minimax value of `t`. -/
theorem alpha_beta_root_equivalence (t : GameTree) (α β : Int)
    (hlo : α < minLeaf t) (hhi : maxLeaf t < β) :
    alphaBeta α β t = minimax t := by
  have hmin : minLeaf t ≤ minimax t := minLeaf_le_minimaxEval true t
  have hmax : minimax t ≤ maxLeaf t := minimaxEval_le_maxLeaf true t
  have hlt : α < β := by omega
  have hspec := knuth_moore_alpha_beta_spec t α β hlt
  exact hspec.2.1 ⟨by omega, by omega⟩

end Algorithms.MinimaxAlphaBeta

#print axioms Algorithms.MinimaxAlphaBeta.knuth_moore_alpha_beta_spec
#print axioms Algorithms.MinimaxAlphaBeta.minLeaf_le_minimaxEval
#print axioms Algorithms.MinimaxAlphaBeta.minimaxEval_le_maxLeaf
#print axioms Algorithms.MinimaxAlphaBeta.alpha_beta_root_equivalence
