/-
  Theorem 96: Linear Programming — Weak Duality & Complementary Slackness
  (von Neumann 1947, Gale–Kuhn–Tucker 1951)

  Pure Lean 4 (zero external dependencies, zero sorry).
  Formalizes primal and dual linear programs over exact integers `Int`
  (equivalently `ℚ` after clearing denominators) and proves:
    1. LP Weak Duality: `dot c x ≤ dot b y` for primal-feasible `x` and dual-feasible `y`.
    2. Optimality Certificate: `dot c x = dot b y` implies `x` is primal-optimal and `y` is dual-optimal.
    3. Complementary Slackness Theorem: `dot c x = dot b y` iff
       `∀ j, x j * ((Aᵀy) j - c j) = 0` and `∀ i, y i * (b i - (Ax) i) = 0`.
-/

namespace Algorithms.LPDuality

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    sumFin f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      simp only [sumFin] at hsum
      have h1 : 0 ≤ sumFin (fun i : Fin n => f i.castSucc) :=
        sumFin_nonneg (fun i => h i.castSucc)
      have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := h ⟨n, Nat.lt_succ_self n⟩
      have htail : sumFin (fun i : Fin n => f i.castSucc) = 0 := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
      have hprev := ih (fun i => h i.castSucc) htail
      intro ⟨k, hk⟩
      by_cases hkn : k < n
      · exact hprev ⟨k, hkn⟩
      · have hkeq : k = n := by omega
        subst hkeq
        exact hlast
  · intro hall
    calc sumFin f = sumFin (fun _ : Fin n => (0 : Int)) := sumFin_congr hall
      _ = 0 := sumFin_zero n

/-- Exact integer vector of dimension `n`. -/
abbrev Vec (n : Nat) := Fin n → Int

/-- Exact integer `m × n` matrix. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → Int

/-- Inner product `uᵀ v`. -/
def dot {n : Nat} (u v : Vec n) : Int :=
  sumFin (fun i => u i * v i)

/-- Matrix-vector product `A x`. -/
def matVec {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m :=
  fun i => sumFin (fun j => A i j * x j)

/-- Transposed matrix-vector product `Aᵀ y`. -/
def matTVec {m n : Nat} (A : Mat m n) (y : Vec m) : Vec n :=
  fun j => sumFin (fun i => A i j * y i)

theorem dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u :=
  sumFin_congr (fun i => Int.mul_comm (u i) (v i))

/-- Bilinear transpose identity: `yᵀ (A x) = xᵀ (Aᵀ y)`. -/
theorem bilinear_transpose {m n : Nat} (A : Mat m n) (x : Vec n) (y : Vec m) :
    dot y (matVec A x) = dot x (matTVec A y) := by
  unfold dot matVec matTVec
  have h1 : sumFin (fun i => y i * sumFin (fun j => A i j * x j)) =
      sumFin (fun i => sumFin (fun j => y i * (A i j * x j))) :=
    sumFin_congr (fun i => (sumFin_mul_left (y i) (fun j => A i j * x j)).symm)
  have h2 : sumFin (fun j => x j * sumFin (fun i => A i j * y i)) =
      sumFin (fun j => sumFin (fun i => x j * (A i j * y i))) :=
    sumFin_congr (fun j => (sumFin_mul_left (x j) (fun i => A i j * y i)).symm)
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr
  intro j
  apply sumFin_congr
  intro i
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (y i) (A i j),
      Int.mul_assoc, Int.mul_comm (y i) (x j), ← Int.mul_assoc, Int.mul_comm (A i j) (x j)]

/-- Primal feasibility: `A x ≤ b` and `x ≥ 0`. -/
def PrimalFeasible {m n : Nat} (A : Mat m n) (b : Vec m) (x : Vec n) : Prop :=
  (∀ i, matVec A x i ≤ b i) ∧ (∀ j, 0 ≤ x j)

/-- Dual feasibility: `Aᵀ y ≥ c` and `y ≥ 0`. -/
def DualFeasible {m n : Nat} (A : Mat m n) (c : Vec n) (y : Vec m) : Prop :=
  (∀ j, c j ≤ matTVec A y j) ∧ (∀ i, 0 ≤ y i)

/-- Primal optimality: `x` is primal-feasible and maximizes `cᵀ x`. -/
def PrimalOptimal {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n) (x : Vec n) : Prop :=
  PrimalFeasible A b x ∧ ∀ x', PrimalFeasible A b x' → dot c x' ≤ dot c x

/-- Dual optimality: `y` is dual-feasible and minimizes `bᵀ y`. -/
def DualOptimal {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n) (y : Vec m) : Prop :=
  DualFeasible A c y ∧ ∀ y', DualFeasible A c y' → dot b y ≤ dot b y'

/-- Complementary slackness conditions between primal `x` and dual `y`. -/
def ComplementarySlackness {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m) : Prop :=
  (∀ j, x j * (matTVec A y j - c j) = 0) ∧ (∀ i, y i * (b i - matVec A x i) = 0)

/-- Exact algebraic decomposition of the duality gap `bᵀ y - cᵀ x` into
    the sum of primal slack terms and dual slack terms. -/
theorem duality_gap_decomp {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m) :
    dot b y - dot c x =
      sumFin (fun i => y i * (b i - matVec A x i)) +
      sumFin (fun j => x j * (matTVec A y j - c j)) := by
  have h1 : sumFin (fun i => y i * (b i - matVec A x i)) = dot b y - dot y (matVec A x) := by
    have heq : sumFin (fun i => y i * (b i - matVec A x i)) =
        sumFin (fun i => y i * b i - y i * matVec A x i) :=
      sumFin_congr (fun i => Int.mul_sub (y i) (b i) (matVec A x i))
    rw [heq, sumFin_sub]
    have hby : sumFin (fun i => y i * b i) = dot b y :=
      sumFin_congr (fun i => Int.mul_comm (y i) (b i))
    rw [hby]
    rfl
  have h2 : sumFin (fun j => x j * (matTVec A y j - c j)) = dot x (matTVec A y) - dot c x := by
    have heq : sumFin (fun j => x j * (matTVec A y j - c j)) =
        sumFin (fun j => x j * matTVec A y j - x j * c j) :=
      sumFin_congr (fun j => Int.mul_sub (x j) (matTVec A y j) (c j))
    rw [heq, sumFin_sub]
    have hcx : sumFin (fun j => x j * c j) = dot c x :=
      sumFin_congr (fun j => Int.mul_comm (x j) (c j))
    rw [hcx]
    rfl
  rw [h1, h2, bilinear_transpose A x y]
  omega

/-- Theorem 1 (LP Weak Duality): for any primal-feasible `x` and dual-feasible `y`,
    `cᵀ x ≤ bᵀ y`. -/
theorem lp_weak_duality {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) :
    dot c x ≤ dot b y := by
  have hgap := duality_gap_decomp A b c x y
  have hs1 : 0 ≤ sumFin (fun i => y i * (b i - matVec A x i)) :=
    sumFin_nonneg (fun i => Int.mul_nonneg (hy.2 i) (Int.sub_nonneg.mpr (hx.1 i)))
  have hs2 : 0 ≤ sumFin (fun j => x j * (matTVec A y j - c j)) :=
    sumFin_nonneg (fun j => Int.mul_nonneg (hx.2 j) (Int.sub_nonneg.mpr (hy.1 j)))
  omega

/-- Theorem 2 (Optimality Certificate): if primal-feasible `x` and dual-feasible `y`
    achieve zero duality gap (`cᵀ x = bᵀ y`), then `x` is primal-optimal and `y` is
    dual-optimal. -/
theorem lp_optimality_certificate {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y)
    (heq : dot c x = dot b y) :
    PrimalOptimal A b c x ∧ DualOptimal A b c y := by
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · intro x' hx'
    have hwd := lp_weak_duality A b c x' y hx' hy
    omega
  · intro y' hy'
    have hwd := lp_weak_duality A b c x y' hx hy'
    omega

/-- Theorem 3 (Complementary Slackness): for primal-feasible `x` and dual-feasible `y`,
    `cᵀ x = bᵀ y` holds if and only if both complementary slackness conditions hold. -/
theorem lp_complementary_slackness {m n : Nat} (A : Mat m n) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) :
    dot c x = dot b y ↔ ComplementarySlackness A b c x y := by
  have hgap := duality_gap_decomp A b c x y
  have hnn1 : ∀ i, 0 ≤ y i * (b i - matVec A x i) :=
    fun i => Int.mul_nonneg (hy.2 i) (Int.sub_nonneg.mpr (hx.1 i))
  have hnn2 : ∀ j, 0 ≤ x j * (matTVec A y j - c j) :=
    fun j => Int.mul_nonneg (hx.2 j) (Int.sub_nonneg.mpr (hy.1 j))
  have hs1 : 0 ≤ sumFin (fun i => y i * (b i - matVec A x i)) := sumFin_nonneg hnn1
  have hs2 : 0 ≤ sumFin (fun j => x j * (matTVec A y j - c j)) := sumFin_nonneg hnn2
  constructor
  · intro heq
    have hsum1 : sumFin (fun i => y i * (b i - matVec A x i)) = 0 := by omega
    have hsum2 : sumFin (fun j => x j * (matTVec A y j - c j)) = 0 := by omega
    exact ⟨(sumFin_eq_zero_iff hnn2).mp hsum2, (sumFin_eq_zero_iff hnn1).mp hsum1⟩
  · rintro ⟨hcs2, hcs1⟩
    have hsum1 : sumFin (fun i => y i * (b i - matVec A x i)) = 0 :=
      (sumFin_eq_zero_iff hnn1).mpr hcs1
    have hsum2 : sumFin (fun j => x j * (matTVec A y j - c j)) = 0 :=
      (sumFin_eq_zero_iff hnn2).mpr hcs2
    omega

#print axioms bilinear_transpose
#print axioms duality_gap_decomp
#print axioms lp_weak_duality
#print axioms lp_optimality_certificate
#print axioms lp_complementary_slackness

end Algorithms.LPDuality
