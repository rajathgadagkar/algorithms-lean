/-
  Theorem 75: Yao's Minimax Principle & Zero-Sum Matrix Game Weak Duality
  (John von Neumann 1928, Andrew Chi-Chih Yao 1977)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.YaoMinimax

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- Sum of a `Nat`-valued function over all `i : Fin k`. -/
def sumFin {k : Nat} (f : Fin k → Nat) : Nat :=
  listSum (List.finRange k) f

/-- A finite discrete probability distribution over `Fin k`, represented in exact
    `Nat` arithmetic as a weight vector with strictly positive total weight `W > 0`. -/
structure Dist (k : Nat) where
  weight : Fin k → Nat
  total_pos : 0 < sumFin weight

/-- Total weight `W = ∑_i weight(i)` of a discrete distribution. -/
def Dist.total {k : Nat} (d : Dist k) : Nat :=
  sumFin d.weight

/-- Minimum of `f` over a non-empty list. -/
def minList {α : Type} (f : α → Nat) : (l : List α) → l ≠ [] → Nat
  | [], h => absurd rfl h
  | [x], _ => f x
  | x :: y :: rest, _ => Nat.min (f x) (minList f (y :: rest) (by simp))

/-- Maximum of `f` over a non-empty list. -/
def maxList {α : Type} (f : α → Nat) : (l : List α) → l ≠ [] → Nat
  | [], h => absurd rfl h
  | [x], _ => f x
  | x :: y :: rest, _ => Nat.max (f x) (maxList f (y :: rest) (by simp))

theorem finRange_ne_nil {k : Nat} (hk : 0 < k) : List.finRange k ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen
  omega

/-- Minimum of `f : Fin k → Nat` for `k > 0`. -/
def minFin {k : Nat} (hk : 0 < k) (f : Fin k → Nat) : Nat :=
  minList f (List.finRange k) (finRange_ne_nil hk)

/-- Maximum of `f : Fin k → Nat` for `k > 0`. -/
def maxFin {k : Nat} (hk : 0 < k) (f : Fin k → Nat) : Nat :=
  maxList f (List.finRange k) (finRange_ne_nil hk)

/-- A finite zero-sum cost matrix `M : Fin m → Fin n → Nat`, where rows `i : Fin m`
    index inputs and columns `j : Fin n` index deterministic algorithms. -/
abbrev CostMatrix (m n : Nat) := Fin m → Fin n → Nat

/-- Expected cost of deterministic algorithm `j` against input distribution `p`,
    scaled by `p.total`: `∑_i p_i * M i j`. -/
def detCost {m n : Nat} (M : CostMatrix m n) (p : Dist m) (j : Fin n) : Nat :=
  sumFin (fun i => p.weight i * M i j)

/-- Expected cost of randomized algorithm `q` on fixed input `i`,
    scaled by `q.total`: `∑_j q_j * M i j`. -/
def randCost {m n : Nat} (M : CostMatrix m n) (q : Dist n) (i : Fin m) : Nat :=
  sumFin (fun j => q.weight j * M i j)

/-- Bilinear expected cost of randomized algorithm `q` against input distribution `p`,
    scaled by `p.total * q.total`: `∑_i p_i * (∑_j q_j * M i j)`. -/
def expCost {m n : Nat} (M : CostMatrix m n) (p : Dist m) (q : Dist n) : Nat :=
  sumFin (fun i => p.weight i * randCost M q i)

/-- Minimum expected cost over all deterministic algorithms against `p` (scaled by `p.total`). -/
def minDetCost {m n : Nat} (M : CostMatrix m n) (hn : 0 < n) (p : Dist m) : Nat :=
  minFin hn (detCost M p)

/-- Maximum (worst-case) expected cost of randomized algorithm `q` over all inputs (scaled by `q.total`). -/
def maxRandCost {m n : Nat} (M : CostMatrix m n) (hm : 0 < m) (q : Dist n) : Nat :=
  maxFin hm (randCost M q)

/-! ### Part 1: Finite Summation, Min/Max, and Bilinear Expectation Identities -/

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

theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.add_mul]

theorem listSum_zero {α : Type} (l : List α) : listSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [listSum, ih]

theorem listSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun x => listSum l₂ (fun y => f x y)) =
      listSum l₂ (fun y => listSum l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil => simp [listSum, listSum_zero]
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, ← listSum_add]

theorem sumFin_congr {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  listSum_congr _ f g (fun x _ => h x)

theorem sumFin_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  listSum_le _ f g (fun x _ => h x)

theorem sumFin_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  listSum_mul_left _ c f

theorem sumFin_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    sumFin (fun i => f i * c) = sumFin f * c :=
  listSum_mul_right _ f c

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
      sumFin (fun j => sumFin (fun i => f i j)) :=
  listSum_comm _ _ f

theorem minList_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (hl : l ≠ []) (x : α), x ∈ l → minList f l hl ≤ f x
  | [], hl, _, _ => absurd rfl hl
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
  | a :: b :: rest, _, x, hx => by
    simp only [minList]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minList_le f (b :: rest) (by simp) x hrest)

theorem minList_exists {α : Type} (f : α → Nat) :
    ∀ (l : List α) (hl : l ≠ []), ∃ x ∈ l, f x = minList f l hl
  | [], hl => absurd rfl hl
  | [a], _ => ⟨a, List.mem_cons_self .., rfl⟩
  | a :: b :: rest, _ => by
    have ⟨y, hy, hfy⟩ := minList_exists f (b :: rest) (by simp)
    simp only [minList]
    by_cases hle : f a ≤ minList f (b :: rest) (by simp)
    · exact ⟨a, List.mem_cons_self .., (Nat.min_eq_left hle).symm⟩
    · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
      rw [hfy]
      exact (Nat.min_eq_right (Nat.le_of_not_le hle)).symm

theorem maxList_ge {α : Type} (f : α → Nat) :
    ∀ (l : List α) (hl : l ≠ []) (x : α), x ∈ l → f x ≤ maxList f l hl
  | [], hl, _, _ => absurd rfl hl
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
  | a :: b :: rest, _, x, hx => by
    simp only [maxList]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxList_ge f (b :: rest) (by simp) x hrest) (Nat.le_max_right _ _)

theorem maxList_exists {α : Type} (f : α → Nat) :
    ∀ (l : List α) (hl : l ≠ []), ∃ x ∈ l, f x = maxList f l hl
  | [], hl => absurd rfl hl
  | [a], _ => ⟨a, List.mem_cons_self .., rfl⟩
  | a :: b :: rest, _ => by
    have ⟨y, hy, hfy⟩ := maxList_exists f (b :: rest) (by simp)
    simp only [maxList]
    by_cases hle : f a ≤ maxList f (b :: rest) (by simp)
    · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
      rw [hfy]
      exact (Nat.max_eq_right hle).symm
    · exact ⟨a, List.mem_cons_self .., (Nat.max_eq_left (Nat.le_of_not_le hle)).symm⟩

theorem minFin_le {k : Nat} (hk : 0 < k) (f : Fin k → Nat) (i : Fin k) :
    minFin hk f ≤ f i :=
  minList_le f (List.finRange k) (finRange_ne_nil hk) i (List.mem_finRange i)

theorem minFin_exists {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i : Fin k, f i = minFin hk f := by
  have ⟨i, _, hi⟩ := minList_exists f (List.finRange k) (finRange_ne_nil hk)
  exact ⟨i, hi⟩

theorem maxFin_ge {k : Nat} (hk : 0 < k) (f : Fin k → Nat) (i : Fin k) :
    f i ≤ maxFin hk f :=
  maxList_ge f (List.finRange k) (finRange_ne_nil hk) i (List.mem_finRange i)

theorem maxFin_exists {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i : Fin k, f i = maxFin hk f := by
  have ⟨i, _, hi⟩ := maxList_exists f (List.finRange k) (finRange_ne_nil hk)
  exact ⟨i, hi⟩

/-- (1) Bilinear Expectation Identity (Fubini / Tonelli for finite sums):
    `∑_i p_i * (∑_j q_j * M i j) = ∑_j q_j * (∑_i p_i * M i j)`. -/
theorem expCost_comm {m n : Nat} (M : CostMatrix m n) (p : Dist m) (q : Dist n) :
    expCost M p q = sumFin (fun j => q.weight j * detCost M p j) := by
  unfold expCost randCost detCost
  calc
    sumFin (fun i => p.weight i * sumFin (fun j => q.weight j * M i j))
      = sumFin (fun i => sumFin (fun j => p.weight i * (q.weight j * M i j))) := by
        apply sumFin_congr; intro i
        exact (sumFin_mul_left (p.weight i) (fun j => q.weight j * M i j)).symm
    _ = sumFin (fun j => sumFin (fun i => p.weight i * (q.weight j * M i j))) :=
        sumFin_comm _
    _ = sumFin (fun j => sumFin (fun i => q.weight j * (p.weight i * M i j))) := by
        apply sumFin_congr; intro j
        apply sumFin_congr; intro i
        rw [Nat.mul_left_comm]
    _ = sumFin (fun j => q.weight j * sumFin (fun i => p.weight i * M i j)) := by
        apply sumFin_congr; intro j
        exact sumFin_mul_left (q.weight j) (fun i => p.weight i * M i j)

/-! ### Part 2: Weak Duality & Yao's Minimax Lower-Bound Principle -/

/-- (2a) Lower Bound of Weak Duality:
    `q.total * minDetCost M hn p ≤ expCost M p q`. -/
theorem weak_duality_lower {m n : Nat} (M : CostMatrix m n) (hn : 0 < n)
    (p : Dist m) (q : Dist n) :
    q.total * minDetCost M hn p ≤ expCost M p q := by
  rw [expCost_comm M p q]
  unfold Dist.total
  rw [← sumFin_mul_right q.weight (minDetCost M hn p)]
  apply sumFin_le; intro j
  exact Nat.mul_le_mul_left (q.weight j) (minFin_le hn (detCost M p) j)

/-- (2b) Upper Bound of Weak Duality:
    `expCost M p q ≤ p.total * maxRandCost M hm q`. -/
theorem weak_duality_upper {m n : Nat} (M : CostMatrix m n) (hm : 0 < m)
    (p : Dist m) (q : Dist n) :
    expCost M p q ≤ p.total * maxRandCost M hm q := by
  unfold expCost Dist.total
  rw [← sumFin_mul_right p.weight (maxRandCost M hm q)]
  apply sumFin_le; intro i
  exact Nat.mul_le_mul_left (p.weight i) (maxFin_ge hm (randCost M q) i)

/-- (2) Combined Weak Duality Inequality (Max-Min ≤ Bilinear Expectation ≤ Min-Max):
    `q.total * minDetCost M hn p ≤ expCost M p q ≤ p.total * maxRandCost M hm q`. -/
theorem weak_duality_bounds {m n : Nat} (M : CostMatrix m n)
    (hm : 0 < m) (hn : 0 < n) (p : Dist m) (q : Dist n) :
    q.total * minDetCost M hn p ≤ expCost M p q ∧
      expCost M p q ≤ p.total * maxRandCost M hm q :=
  ⟨weak_duality_lower M hn p q, weak_duality_upper M hm p q⟩

/-- (3) Yao's Minimax Lower-Bound Principle (Yao 1977):
    For ANY finite cost matrix `M`, ANY input distribution `p`, and ANY randomized
    algorithm `q`, the worst-case expected cost of `q` is at least the minimum
    expected cost of a deterministic algorithm against `p` (in exact scaled `Nat`
    arithmetic, clearing `p.total * q.total > 0`):
    `q.total * minDetCost M hn p ≤ p.total * maxRandCost M hm q`. -/
theorem yao_minimax_principle {m n : Nat} (M : CostMatrix m n)
    (hm : 0 < m) (hn : 0 < n) (p : Dist m) (q : Dist n) :
    q.total * minDetCost M hn p ≤ p.total * maxRandCost M hm q :=
  Nat.le_trans (weak_duality_lower M hn p q) (weak_duality_upper M hm p q)

/-- Corollary: Every input distribution `p` admits an optimal deterministic response `j*`,
    and every randomized algorithm `q` admits a worst-case input `i*`, satisfying
    `q.total * detCost M p j* ≤ p.total * randCost M q i*`. -/
theorem yao_minimax_attained {m n : Nat} (M : CostMatrix m n)
    (hm : 0 < m) (hn : 0 < n) (p : Dist m) (q : Dist n) :
    ∃ (jStar : Fin n) (iStar : Fin m),
      detCost M p jStar = minDetCost M hn p ∧
      randCost M q iStar = maxRandCost M hm q ∧
      q.total * detCost M p jStar ≤ p.total * randCost M q iStar := by
  have ⟨jStar, hj⟩ := minFin_exists hn (detCost M p)
  have ⟨iStar, hi⟩ := maxFin_exists hm (randCost M q)
  refine ⟨jStar, iStar, hj, hi, ?_⟩
  rw [hj, hi]
  exact yao_minimax_principle M hm hn p q

/-- Pure-strategy weak duality (max-min ≤ min-max) for any finite matrix `M`. -/
theorem pure_maxmin_le_minmax {m n : Nat} (M : CostMatrix m n)
    (hm : 0 < m) (hn : 0 < n) :
    maxFin hm (fun i => minFin hn (fun j => M i j)) ≤
      minFin hn (fun j => maxFin hm (fun i => M i j)) := by
  have ⟨i0, hi0⟩ := maxFin_exists hm (fun i => minFin hn (fun j => M i j))
  have ⟨j0, hj0⟩ := minFin_exists hn (fun j => maxFin hm (fun i => M i j))
  rw [← hi0, ← hj0]
  exact Nat.le_trans (minFin_le hn (fun j => M i0 j) j0) (maxFin_ge hm (fun i => M i j0) i0)

end Algorithms.YaoMinimax

#print axioms Algorithms.YaoMinimax.expCost_comm
#print axioms Algorithms.YaoMinimax.weak_duality_bounds
#print axioms Algorithms.YaoMinimax.yao_minimax_principle
#print axioms Algorithms.YaoMinimax.yao_minimax_attained
#print axioms Algorithms.YaoMinimax.pure_maxmin_le_minmax
