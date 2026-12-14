/-
  Theorem 36: Master Theorem for Divide-and-Conquer Recurrences
  (Bentley–Haken–Saxe 1980; Cormen–Leiserson–Rivest–Stein)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.MasterTheorem

/-- Exact divide-and-conquer recurrence `T(n)` evaluated at powers of `b`, i.e., `n = b ^ k`:
    `T 0 = c₀` and `T (k + 1) = a * T k + f (b ^ (k + 1))`. -/
def T (a b : Nat) (f : Nat → Nat) (c₀ : Nat) : Nat → Nat
  | 0 => c₀
  | k + 1 => a * T a b f c₀ k + f (b ^ (k + 1))

/-- Finite sum `∑_{i=0}^{k-1} g i`. -/
def sumRange (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange g k + g k

/-- Non-leaf (combine-work) contribution of the recursion tree:
    `treeWork a b f k = ∑_{i=0}^{k-1} a ^ i * f (b ^ (k - i))`. -/
def treeWork (a b : Nat) (f : Nat → Nat) (k : Nat) : Nat :=
  sumRange (fun i => a ^ i * f (b ^ (k - i))) k

/-! ### Helper Lemmas for Finite Sums -/

theorem sumRange_shift (g : Nat → Nat) (k : Nat) :
    sumRange g (k + 1) = g 0 + sumRange (fun i => g (i + 1)) k := by
  induction k with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    change sumRange g (k + 1) + g (k + 1) = g 0 + (sumRange (fun i => g (i + 1)) k + g (k + 1))
    rw [ih, Nat.add_assoc]

theorem mul_sumRange (c : Nat) (g : Nat → Nat) (k : Nat) :
    c * sumRange g k = sumRange (fun i => c * g i) k := by
  induction k with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_le_sumRange {g h : Nat → Nat} (k : Nat)
    (hle : ∀ i, i < k → g i ≤ h i) :
    sumRange g k ≤ sumRange h k := by
  induction k with
  | zero =>
    exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 : sumRange g k ≤ sumRange h k :=
      ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 : g k ≤ h k := hle k (Nat.lt_succ_self k)
    exact Nat.add_le_add h1 h2

theorem sumRange_const (c k : Nat) :
    sumRange (fun _ => c) k = c * k := by
  induction k with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_succ]

/-! ### Part 1: Exact Recursion-Tree Expansion -/

theorem treeWork_zero (a b : Nat) (f : Nat → Nat) :
    treeWork a b f 0 = 0 := rfl

theorem treeWork_succ (a b : Nat) (f : Nat → Nat) (k : Nat) :
    treeWork a b f (k + 1) = a * treeWork a b f k + f (b ^ (k + 1)) := by
  unfold treeWork
  rw [sumRange_shift]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
  rw [Nat.add_comm]
  congr 1
  rw [mul_sumRange]
  have heq : (fun i => a * (a ^ i * f (b ^ (k - i)))) =
             (fun i => a ^ (i + 1) * f (b ^ (k + 1 - (i + 1)))) := by
    funext i
    rw [Nat.succ_sub_succ, Nat.pow_succ', Nat.mul_assoc]
  rw [heq]

/-- **Recursion-Tree Expansion:**
    `T a b f c₀ k = a ^ k * c₀ + ∑_{i=0}^{k-1} a ^ i * f (b ^ (k - i))`. -/
theorem recursion_tree_expansion (a b : Nat) (f : Nat → Nat) (c₀ k : Nat) :
    T a b f c₀ k = a ^ k * c₀ + treeWork a b f k := by
  induction k with
  | zero =>
    simp [T, treeWork, sumRange]
  | succ k ih =>
    rw [T, ih, treeWork_succ, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

/-- Universal leaf lower bound: `a ^ k * c₀ ≤ T a b f c₀ k`. -/
theorem T_ge_leaves (a b : Nat) (f : Nat → Nat) (c₀ k : Nat) :
    a ^ k * c₀ ≤ T a b f c₀ k := by
  rw [recursion_tree_expansion]
  exact Nat.le_add_right _ _

/-- Universal root lower bound for `k ≥ 1`: `f (b ^ k) ≤ T a b f c₀ k`. -/
theorem T_ge_root (a b : Nat) (f : Nat → Nat) (c₀ k : Nat) (hk : 1 ≤ k) :
    f (b ^ k) ≤ T a b f c₀ k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [T]
    exact Nat.le_add_left _ _

/-! ### Part 2: Master Theorem — Case 1 (Leaf-Dominated) -/

/-- Auxiliary geometric-decay invariant for Case 1:
    if `q * f (b ^ (j + 1)) ≤ p * a * f (b ^ j)` with `p < q`, then
    `(q - p) * treeWork a b f k + p * f (b ^ k) ≤ p * a ^ k * f 1`. -/
private theorem case1_work_invariant (a b : Nat) (f : Nat → Nat) (p q : Nat)
    (hpq : p < q)
    (hdecay : ∀ j, q * f (b ^ (j + 1)) ≤ p * a * f (b ^ j)) :
    ∀ k, (q - p) * treeWork a b f k + p * f (b ^ k) ≤ p * a ^ k * f 1
  | 0 => by
    simp [treeWork, sumRange]
  | k + 1 => by
    have ih := case1_work_invariant a b f p q hpq hdecay k
    rw [treeWork_succ, Nat.mul_add, Nat.add_assoc]
    have hcombine : (q - p) * f (b ^ (k + 1)) + p * f (b ^ (k + 1)) = q * f (b ^ (k + 1)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
    rw [hcombine]
    have hstep : (q - p) * (a * treeWork a b f k) + q * f (b ^ (k + 1)) ≤
        (q - p) * (a * treeWork a b f k) + p * a * f (b ^ k) :=
      Nat.add_le_add_left (hdecay k) _
    have hfactor : (q - p) * (a * treeWork a b f k) + p * a * f (b ^ k) =
        a * ((q - p) * treeWork a b f k + p * f (b ^ k)) := by
      rw [Nat.mul_add]
      have h1 : (q - p) * (a * treeWork a b f k) = a * ((q - p) * treeWork a b f k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q - p) a, Nat.mul_assoc]
      have h2 : p * a * f (b ^ k) = a * (p * f (b ^ k)) := by
        rw [Nat.mul_comm p a, Nat.mul_assoc]
      rw [h1, h2]
    have hmul : a * ((q - p) * treeWork a b f k + p * f (b ^ k)) ≤
        a * (p * a ^ k * f 1) :=
      Nat.mul_le_mul_left a ih
    have hrhs : a * (p * a ^ k * f 1) = p * a ^ (k + 1) * f 1 := by
      rw [Nat.pow_succ']
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_assoc p a (a ^ k)]
    exact Nat.le_trans hstep (hfactor ▸ hrhs ▸ hmul)

/-- **Master Theorem — Case 1 (Leaf-Dominated, Ratio Form):**
    If `q * f (b ^ (j + 1)) ≤ p * a * f (b ^ j)` for all `j` with `p < q`
    (equivalently `f (b ^ (j + 1)) / f (b ^ j) ≤ (p / q) * a < a`), then
    `T(b^k) = Θ(a^k)` with explicit `Nat` constants:
    `a ^ k * c₀ ≤ T a b f c₀ k` and
    `(q - p) * T a b f c₀ k ≤ ((q - p) * c₀ + p * f 1) * a ^ k`. -/
theorem master_case1 (a b : Nat) (f : Nat → Nat) (c₀ p q : Nat)
    (hpq : p < q)
    (hdecay : ∀ j, q * f (b ^ (j + 1)) ≤ p * a * f (b ^ j)) (k : Nat) :
    a ^ k * c₀ ≤ T a b f c₀ k ∧
    (q - p) * T a b f c₀ k ≤ ((q - p) * c₀ + p * f 1) * a ^ k := by
  refine ⟨T_ge_leaves a b f c₀ k, ?_⟩
  rw [recursion_tree_expansion, Nat.mul_add]
  have hwork : (q - p) * treeWork a b f k ≤ p * a ^ k * f 1 :=
    Nat.le_trans (Nat.le_add_right _ _) (case1_work_invariant a b f p q hpq hdecay k)
  have h1 : (q - p) * (a ^ k * c₀) + (q - p) * treeWork a b f k ≤
      (q - p) * (a ^ k * c₀) + p * a ^ k * f 1 :=
    Nat.add_le_add_left hwork _
  have h2 : (q - p) * (a ^ k * c₀) + p * a ^ k * f 1 =
      ((q - p) * c₀ + p * f 1) * a ^ k := by
    rw [Nat.add_mul]
    have ha : (q - p) * (a ^ k * c₀) = (q - p) * c₀ * a ^ k := by
      rw [Nat.mul_comm (a ^ k) c₀, ← Nat.mul_assoc]
    have hb : p * a ^ k * f 1 = p * f 1 * a ^ k := by
      rw [Nat.mul_assoc, Nat.mul_comm (a ^ k) (f 1), ← Nat.mul_assoc]
    rw [ha, hb]
  exact h2 ▸ h1

/-- Exact geometric sum identity:
    `(a - r) * ∑_{i=0}^{k-1} a^i * r^(k-i) + r^(k+1) = r * a^k` for `r ≤ a`. -/
private theorem geom_sum_exact (a r : Nat) (hra : r ≤ a) :
    ∀ k, (a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k + r ^ (k + 1) = r * a ^ k
  | 0 => by
    simp [sumRange]
  | k + 1 => by
    have ih := geom_sum_exact a r hra k
    rw [sumRange_shift]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    have hshift : sumRange (fun i => a ^ (i + 1) * r ^ (k + 1 - (i + 1))) k =
        a * sumRange (fun i => a ^ i * r ^ (k - i)) k := by
      rw [mul_sumRange]
      congr 1
      funext i
      rw [Nat.succ_sub_succ, Nat.pow_succ', Nat.mul_assoc]
    rw [hshift, Nat.mul_add]
    have hcomm : (a - r) * (a * sumRange (fun i => a ^ i * r ^ (k - i)) k) =
        a * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a - r) a, Nat.mul_assoc]
    rw [hcomm]
    have hsplit : (a - r) * r ^ (k + 1) + r ^ (k + 2) = a * r ^ (k + 1) := by
      have hpow : r ^ (k + 2) = r * r ^ (k + 1) := Nat.pow_succ'
      rw [hpow, ← Nat.add_mul, Nat.sub_add_cancel hra]
    calc
      (a - r) * r ^ (k + 1) + a * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k) + r ^ (k + 2)
          = a * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k) + ((a - r) * r ^ (k + 1) + r ^ (k + 2)) := by
            omega
      _ = a * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k) + a * r ^ (k + 1) := by
            rw [hsplit]
      _ = a * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k + r ^ (k + 1)) := by
            rw [Nat.mul_add]
      _ = a * (r * a ^ k) := by
            rw [ih]
      _ = r * a ^ (k + 1) := by
            rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm a r, Nat.mul_assoc]

private theorem geom_sum_le (a r : Nat) (hra : r < a) (k : Nat) :
    (a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k ≤ r * a ^ k := by
  have h := geom_sum_exact a r (Nat.le_of_lt hra) k
  omega

/-- **Master Theorem — Case 1 (Polynomial Domination Form):**
    If `f (b ^ j) ≤ C * r ^ j` for all `j ≥ 1` with `r < a` (e.g., `f(n) = O(n^c)` with `b^c < a`),
    then `T(b^k) = Θ(a^k)`:
    `a ^ k * c₀ ≤ T a b f c₀ k` and
    `(a - r) * T a b f c₀ k ≤ ((a - r) * c₀ + C * r) * a ^ k`. -/
theorem master_case1_poly (a b : Nat) (f : Nat → Nat) (c₀ C r : Nat)
    (hra : r < a) (hf : ∀ j, 1 ≤ j → f (b ^ j) ≤ C * r ^ j) (k : Nat) :
    a ^ k * c₀ ≤ T a b f c₀ k ∧
    (a - r) * T a b f c₀ k ≤ ((a - r) * c₀ + C * r) * a ^ k := by
  refine ⟨T_ge_leaves a b f c₀ k, ?_⟩
  rw [recursion_tree_expansion, Nat.mul_add]
  have hwork_le : treeWork a b f k ≤ C * sumRange (fun i => a ^ i * r ^ (k - i)) k := by
    unfold treeWork
    rw [mul_sumRange]
    apply sumRange_le_sumRange
    intro i hi
    have hpos : 1 ≤ k - i := by omega
    have hfi := hf (k - i) hpos
    have hmul := Nat.mul_le_mul_left (a ^ i) hfi
    have hrearr : a ^ i * (C * r ^ (k - i)) = C * (a ^ i * r ^ (k - i)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a ^ i) C, Nat.mul_assoc]
    exact hrearr ▸ hmul
  have hgeom : (a - r) * treeWork a b f k ≤ C * (r * a ^ k) := by
    calc
      (a - r) * treeWork a b f k
          ≤ (a - r) * (C * sumRange (fun i => a ^ i * r ^ (k - i)) k) :=
            Nat.mul_le_mul_left (a - r) hwork_le
      _ = C * ((a - r) * sumRange (fun i => a ^ i * r ^ (k - i)) k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (a - r) C, Nat.mul_assoc]
      _ ≤ C * (r * a ^ k) :=
            Nat.mul_le_mul_left C (geom_sum_le a r hra k)
  have hsum : (a - r) * (a ^ k * c₀) + (a - r) * treeWork a b f k ≤
      (a - r) * (a ^ k * c₀) + C * (r * a ^ k) :=
    Nat.add_le_add_left hgeom _
  have hrhs : (a - r) * (a ^ k * c₀) + C * (r * a ^ k) = ((a - r) * c₀ + C * r) * a ^ k := by
    rw [Nat.add_mul]
    have h1 : (a - r) * (a ^ k * c₀) = (a - r) * c₀ * a ^ k := by
      rw [Nat.mul_comm (a ^ k) c₀, ← Nat.mul_assoc]
    have h2 : C * (r * a ^ k) = C * r * a ^ k := by
      rw [Nat.mul_assoc]
    rw [h1, h2]
  exact hrhs ▸ hsum

/-! ### Part 3: Master Theorem — Case 2 (Balanced) -/

/-- **Master Theorem — Case 2 (Exact Balanced Form):**
    If `f (b ^ j) = c * a ^ j` for all `j ≥ 1`, then
    `T a b f c₀ k = a ^ k * (c₀ + c * k)`, i.e., `Θ(a^k * log_b n)`. -/
theorem master_case2_exact (a b : Nat) (f : Nat → Nat) (c₀ c : Nat)
    (hf : ∀ j, 1 ≤ j → f (b ^ j) = c * a ^ j) (k : Nat) :
    T a b f c₀ k = a ^ k * (c₀ + c * k) := by
  induction k with
  | zero =>
    simp [T]
  | succ k ih =>
    rw [T, ih, hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
    have h1 : a * (a ^ k * (c₀ + c * k)) = a ^ (k + 1) * (c₀ + c * k) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ']
    have h2 : c * a ^ (k + 1) = a ^ (k + 1) * c := Nat.mul_comm _ _
    rw [h1, h2, ← Nat.mul_add, Nat.add_assoc, ← Nat.mul_succ]

/-- **Master Theorem — Case 2 (Two-Sided Asymptotic Form):**
    If `c₁ * a ^ j ≤ f (b ^ j) ≤ c₂ * a ^ j` for all `j ≥ 1`, then
    `a ^ k * (c₀ + c₁ * k) ≤ T a b f c₀ k ≤ a ^ k * (c₀ + c₂ * k)`. -/
theorem master_case2 (a b : Nat) (f : Nat → Nat) (c₀ c₁ c₂ : Nat)
    (hlo : ∀ j, 1 ≤ j → c₁ * a ^ j ≤ f (b ^ j))
    (hhi : ∀ j, 1 ≤ j → f (b ^ j) ≤ c₂ * a ^ j) (k : Nat) :
    a ^ k * (c₀ + c₁ * k) ≤ T a b f c₀ k ∧
    T a b f c₀ k ≤ a ^ k * (c₀ + c₂ * k) := by
  induction k with
  | zero =>
    simp [T]
  | succ k ih =>
    rw [T]
    have h1 : a ^ (k + 1) * (c₀ + c₁ * (k + 1)) =
        a * (a ^ k * (c₀ + c₁ * k)) + c₁ * a ^ (k + 1) := by
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc,
          Nat.mul_comm (a * a ^ k) c₁]
    have h2 : a ^ (k + 1) * (c₀ + c₂ * (k + 1)) =
        a * (a ^ k * (c₀ + c₂ * k)) + c₂ * a ^ (k + 1) := by
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc,
          Nat.mul_comm (a * a ^ k) c₂]
    constructor
    · rw [h1]
      exact Nat.add_le_add (Nat.mul_le_mul_left a ih.1)
        (hlo (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
    · rw [h2]
      exact Nat.add_le_add (Nat.mul_le_mul_left a ih.2)
        (hhi (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-! ### Part 4: Master Theorem — Case 3 (Root-Dominated) -/

/-- Auxiliary geometric-growth invariant for Case 3:
    under the regularity condition `q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))` with `p < q`,
    `(q - p) * treeWork a b f k ≤ q * f (b ^ k)`. -/
private theorem case3_work_bound (a b : Nat) (f : Nat → Nat) (p q : Nat)
    (hpq : p < q)
    (hreg : ∀ j, q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))) :
    ∀ k, (q - p) * treeWork a b f k ≤ q * f (b ^ k)
  | 0 => by
    simp [treeWork, sumRange]
  | k + 1 => by
    have ih := case3_work_bound a b f p q hpq hreg k
    rw [treeWork_succ, Nat.mul_add]
    have h1 : (q - p) * (a * treeWork a b f k) = a * ((q - p) * treeWork a b f k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - p) a, Nat.mul_assoc]
    have h2 : a * ((q - p) * treeWork a b f k) ≤ a * (q * f (b ^ k)) :=
      Nat.mul_le_mul_left a ih
    have h3 : a * (q * f (b ^ k)) = q * a * f (b ^ k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a q]
    have h4 : (q - p) * (a * treeWork a b f k) ≤ p * f (b ^ (k + 1)) :=
      Nat.le_trans (h1 ▸ h2) (h3 ▸ hreg k)
    have h5 : (q - p) * (a * treeWork a b f k) + (q - p) * f (b ^ (k + 1)) ≤
        p * f (b ^ (k + 1)) + (q - p) * f (b ^ (k + 1)) :=
      Nat.add_le_add_right h4 _
    have h6 : p * f (b ^ (k + 1)) + (q - p) * f (b ^ (k + 1)) = q * f (b ^ (k + 1)) := by
      rw [← Nat.add_mul, Nat.add_comm p (q - p), Nat.sub_add_cancel (Nat.le_of_lt hpq)]
    exact h6 ▸ h5

/-- Under regularity `q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))` with `p < q`,
    `a ^ k * f 1 ≤ f (b ^ k)` for all `k`. -/
theorem case3_root_dominates_leaves (a b : Nat) (f : Nat → Nat) (p q : Nat)
    (hpq : p < q)
    (hreg : ∀ j, q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))) :
    ∀ k, a ^ k * f 1 ≤ f (b ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := case3_root_dominates_leaves a b f p q hpq hreg k
    have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le p) hpq
    have hstep : q * (a * f (b ^ k)) ≤ q * f (b ^ (k + 1)) := by
      calc
        q * (a * f (b ^ k)) = q * a * f (b ^ k) := (Nat.mul_assoc q a _).symm
        _ ≤ p * f (b ^ (k + 1)) := hreg k
        _ ≤ q * f (b ^ (k + 1)) := Nat.mul_le_mul_right _ (Nat.le_of_lt hpq)
    have hcancel : a * f (b ^ k) ≤ f (b ^ (k + 1)) :=
      Nat.le_of_mul_le_mul_left hstep hqpos
    calc
      a ^ (k + 1) * f 1 = a * (a ^ k * f 1) := by rw [Nat.pow_succ', Nat.mul_assoc]
      _ ≤ a * f (b ^ k) := Nat.mul_le_mul_left a ih
      _ ≤ f (b ^ (k + 1)) := hcancel

/-- **Master Theorem — Case 3 (Root-Dominated, General Regularity Form):**
    If `q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))` for all `j` with `p < q` and `c₀ ≤ C * f 1`,
    then `T(b^k) = Θ(f(b^k))`:
    for all `k ≥ 1`, `f (b ^ k) ≤ T a b f c₀ k`, and for all `k`,
    `(q - p) * T a b f c₀ k ≤ ((q - p) * C + q) * f (b ^ k)`. -/
theorem master_case3 (a b : Nat) (f : Nat → Nat) (c₀ C p q : Nat)
    (hpq : p < q)
    (hc₀ : c₀ ≤ C * f 1)
    (hreg : ∀ j, q * a * f (b ^ j) ≤ p * f (b ^ (j + 1))) (k : Nat) :
    (1 ≤ k → f (b ^ k) ≤ T a b f c₀ k) ∧
    (q - p) * T a b f c₀ k ≤ ((q - p) * C + q) * f (b ^ k) := by
  refine ⟨fun hk => T_ge_root a b f c₀ k hk, ?_⟩
  rw [recursion_tree_expansion, Nat.mul_add]
  have hleaves : a ^ k * c₀ ≤ C * f (b ^ k) := by
    calc
      a ^ k * c₀ ≤ a ^ k * (C * f 1) := Nat.mul_le_mul_left _ hc₀
      _ = C * (a ^ k * f 1) := by rw [← Nat.mul_assoc, Nat.mul_comm (a ^ k) C, Nat.mul_assoc]
      _ ≤ C * f (b ^ k) := Nat.mul_le_mul_left C (case3_root_dominates_leaves a b f p q hpq hreg k)
  have h1 : (q - p) * (a ^ k * c₀) ≤ (q - p) * (C * f (b ^ k)) :=
    Nat.mul_le_mul_left (q - p) hleaves
  have h2 : (q - p) * treeWork a b f k ≤ q * f (b ^ k) :=
    case3_work_bound a b f p q hpq hreg k
  have h3 := Nat.add_le_add h1 h2
  have hrhs : (q - p) * (C * f (b ^ k)) + q * f (b ^ k) = ((q - p) * C + q) * f (b ^ k) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  exact hrhs ▸ h3

/-- **Master Theorem — Case 3 (CLRS Regularity Form `d * a * f(b^j) ≤ (d - 1) * f(b^(j+1))`):**
    Specializing `q = d` and `p = d - 1` (for `d ≥ 1`) with `c₀ ≤ f 1` gives
    `f (b ^ k) ≤ T a b f c₀ k ≤ (d + 1) * f (b ^ k)` for all `k ≥ 1`. -/
theorem master_case3_regularity (a b : Nat) (f : Nat → Nat) (c₀ d : Nat)
    (hd : 1 ≤ d)
    (hc₀ : c₀ ≤ f 1)
    (hreg : ∀ j, d * a * f (b ^ j) ≤ (d - 1) * f (b ^ (j + 1))) (k : Nat) :
    (1 ≤ k → f (b ^ k) ≤ T a b f c₀ k) ∧
    T a b f c₀ k ≤ (d + 1) * f (b ^ k) := by
  have hpq : d - 1 < d := by omega
  have hsub : d - (d - 1) = 1 := by omega
  have h := master_case3 a b f c₀ 1 (d - 1) d hpq (by simpa using hc₀) hreg k
  rw [hsub, Nat.one_mul, Nat.one_mul, Nat.add_comm 1 d] at h
  exact h

end Algorithms.MasterTheorem

#print axioms Algorithms.MasterTheorem.recursion_tree_expansion
#print axioms Algorithms.MasterTheorem.master_case1
#print axioms Algorithms.MasterTheorem.master_case1_poly
#print axioms Algorithms.MasterTheorem.master_case2_exact
#print axioms Algorithms.MasterTheorem.master_case2
#print axioms Algorithms.MasterTheorem.master_case3
#print axioms Algorithms.MasterTheorem.master_case3_regularity
