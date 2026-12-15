namespace Algorithms.FloydCycleDetection

/-- `k`-fold iteration of a function `f` starting from `x`. -/
def iter (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_add (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add, iter, iter, ih]

/-- An orbit `t ↦ iter f t x` is eventually periodic with preperiod `μ` and period `lam > 0`
    if `iter f (t + lam) x = iter f t x` for all `t ≥ μ`. -/
def EventuallyPeriodic (f : α → α) (x : α) (μ lam : Nat) : Prop :=
  0 < lam ∧ ∀ t, μ ≤ t → iter f (t + lam) x = iter f t x

/-- `lam` is the minimal period starting at `μ`: `EventuallyPeriodic f x μ lam` holds,
    and no strictly smaller positive shift returns to `iter f μ x`. -/
def MinimalPeriod (f : α → α) (x : α) (μ lam : Nat) : Prop :=
  EventuallyPeriodic f x μ lam ∧ ∀ d, 0 < d → d < lam → iter f (μ + d) x ≠ iter f μ x

/-- Periodicity extends to all multiples of the period `lam`. -/
theorem iter_add_mul_period (f : α → α) (x : α) (μ lam : Nat)
    (hep : EventuallyPeriodic f x μ lam) :
    ∀ m t, μ ≤ t → iter f (t + m * lam) x = iter f t x := by
  intro m
  induction m with
  | zero =>
    intro t _
    simp
  | succ m ih =>
    intro t ht
    have hstep : t + (m + 1) * lam = (t + m * lam) + lam := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hstep, hep.2 (t + m * lam) (by omega), ih t ht]

/-- If `iter f k x = iter f (2 * k) x`, then `iter f (t + k) x = iter f t x` for all `t ≥ k`. -/
theorem iter_periodic_from_meeting (f : α → α) (x : α) (k : Nat)
    (hmeet : iter f k x = iter f (2 * k) x) :
    ∀ t, k ≤ t → iter f (t + k) x = iter f t x := by
  intro t ht
  have h1 : t = (t - k) + k := by omega
  have h2 : t + k = (t - k) + 2 * k := by omega
  rw [h2, iter_add, ← hmeet, ← iter_add, ← h1]

/-! ### Pigeonhole Principle on `Fin` and Eventual Periodicity of Finite Endofunctions -/

/-- Pigeonhole Principle: every function `Fin (n + 1) → Fin n` has a collision `i < j`. -/
theorem pigeonhole_fin :
    ∀ {n : Nat} (g : Fin (n + 1) → Fin n),
      ∃ i j : Fin (n + 1), i.val < j.val ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, g => by
    by_cases hlast : ∃ i : Fin (n + 1), g ⟨i.val, by omega⟩ = g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    · rcases hlast with ⟨i, hi⟩
      exact ⟨⟨i.val, by omega⟩, ⟨n + 1, Nat.lt_succ_self (n + 1)⟩, i.isLt, hi⟩
    · have hne : ∀ i : Fin (n + 1),
          (g ⟨i.val, by omega⟩).val ≠ (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).val := by
        intro i heq
        apply hlast
        exact ⟨i, Fin.ext heq⟩
      let y := (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).val
      have hy : y < n + 1 := (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).isLt
      let g' : Fin (n + 1) → Fin n := fun i =>
        let v := (g ⟨i.val, by omega⟩).val
        have hv : v < n + 1 := (g ⟨i.val, by omega⟩).isLt
        have hvy : v ≠ y := hne i
        if hlt : v < y then
          ⟨v, by omega⟩
        else
          ⟨v - 1, by omega⟩
      rcases pigeonhole_fin g' with ⟨i, j, hij, hEq⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
      have hval : (g' i).val = (g' j).val := congrArg Fin.val hEq
      have hne_i : (g ⟨i.val, by omega⟩).val ≠ y := hne i
      have hne_j : (g ⟨j.val, by omega⟩).val ≠ y := hne j
      apply Fin.ext
      dsimp only [g'] at hval
      by_cases hi_lt : (g ⟨i.val, by omega⟩).val < y <;>
        by_cases hj_lt : (g ⟨j.val, by omega⟩).val < y <;>
        simp [hi_lt, hj_lt] at hval <;> omega

/-- Every orbit of a finite endofunction `f : Fin n → Fin n` is eventually periodic. -/
theorem fin_eventually_periodic {n : Nat} (f : Fin n → Fin n) (x : Fin n) :
    ∃ μ lam, EventuallyPeriodic f x μ lam := by
  let g : Fin (n + 1) → Fin n := fun i => iter f i.val x
  rcases pigeonhole_fin g with ⟨i, j, hij, hEq⟩
  refine ⟨i.val, j.val - i.val, by omega, ?_⟩
  intro t ht
  have h1 : t = (t - i.val) + i.val := by omega
  have h2 : t + (j.val - i.val) = (t - i.val) + j.val := by omega
  rw [h2, iter_add]
  have hEq' : iter f i.val x = iter f j.val x := hEq
  rw [← hEq', ← iter_add, ← h1]

/-! ### Floyd's Tortoise and Hare Theorems -/

/-- **Floyd's Meeting Guarantee**:
    If the orbit of `x` under `f` is eventually periodic with preperiod `μ` and period `lam > 0`,
    then there exists `k` with `1 ≤ k ≤ μ + lam` (and `μ ≤ k`, `lam ∣ k`) such that the tortoise
    at step `k` meets the hare at step `2 * k`: `iter f k x = iter f (2 * k) x`. -/
theorem floyd_meeting (f : α → α) (x : α) (μ lam : Nat)
    (hep : EventuallyPeriodic f x μ lam) :
    ∃ k, 1 ≤ k ∧ k ≤ μ + lam ∧ μ ≤ k ∧ lam ∣ k ∧ iter f k x = iter f (2 * k) x := by
  have hlam : 0 < lam := hep.1
  let m := μ / lam + 1
  let k := m * lam
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : 1 ≤ k := by
    have : 1 * 1 ≤ m * lam := Nat.mul_le_mul hm hlam
    simpa using this
  have hdiv_mod : lam * (μ / lam) + μ % lam = μ := Nat.div_add_mod μ lam
  have hmod_lt : μ % lam < lam := Nat.mod_lt μ hlam
  have hk_eq : k = (μ / lam) * lam + lam := by
    dsimp only [k, m]
    rw [Nat.succ_mul]
  have hmul_comm : (μ / lam) * lam = lam * (μ / lam) := Nat.mul_comm _ _
  have hk_le : k ≤ μ + lam := by omega
  have hmu_le_k : μ ≤ k := by omega
  have hdvd : lam ∣ k := ⟨m, by dsimp only [k]; rw [Nat.mul_comm]⟩
  have hmeet : iter f k x = iter f (2 * k) x := by
    have h2k : 2 * k = k + m * lam := by dsimp only [k]; omega
    rw [h2k, iter_add_mul_period f x μ lam hep m k hmu_le_k]
  exact ⟨k, hk_pos, hk_le, hmu_le_k, hdvd, hmeet⟩

/-- **Cycle-Entry Recovery**:
    Whenever the tortoise and hare meet at step `k` (`iter f k x = iter f (2 * k) x`)
    on an eventually periodic orbit with preperiod `μ` and period `lam > 0`,
    advancing both `x` and `iter f k x` by `μ` steps reaches the exact cycle entry
    `iter f μ x`. -/
theorem floyd_cycle_entry_recovery (f : α → α) (x : α) (μ lam k : Nat)
    (hep : EventuallyPeriodic f x μ lam)
    (hmeet : iter f k x = iter f (2 * k) x) :
    iter f μ (iter f k x) = iter f μ x := by
  have hlam : 0 < lam := hep.1
  let q := k * lam
  have hq_ge : k ≤ q := by
    have : k * 1 ≤ k * lam := Nat.mul_le_mul_left k hlam
    simpa [q] using this
  rw [← iter_add]
  have h1 : iter f (μ + k) x = iter f ((μ + k) + k * lam) x :=
    (iter_add_mul_period f x μ lam hep k (μ + k) (by omega)).symm
  have h2 : (μ + k) + k * lam = (μ + q) + k := by dsimp only [q]; omega
  have h3 : iter f ((μ + q) + k) x = iter f (μ + q) x :=
    iter_periodic_from_meeting f x k hmeet (μ + q) (by omega)
  have h4 : iter f (μ + q) x = iter f μ x :=
    iter_add_mul_period f x μ lam hep k μ (Nat.le_refl μ)
  rw [h1, h2, h3, h4]

/-- **Period Divisibility at Meeting Point**:
    When `lam` is the minimal period starting at `μ`, any meeting step `k`
    (`iter f k x = iter f (2 * k) x`) is an exact multiple of `lam`. -/
theorem floyd_meeting_dvd_period (f : α → α) (x : α) (μ lam k : Nat)
    (hmin : MinimalPeriod f x μ lam)
    (hmeet : iter f k x = iter f (2 * k) x) :
    lam ∣ k := by
  have hep := hmin.1
  have hlam : 0 < lam := hep.1
  have hrec : iter f (μ + k) x = iter f μ x := by
    rw [iter_add]
    exact floyd_cycle_entry_recovery f x μ lam k hep hmeet
  have hdiv_mod : lam * (k / lam) + k % lam = k := Nat.div_add_mod k lam
  have hmod_lt : k % lam < lam := Nat.mod_lt k hlam
  have hshift : iter f (μ + k % lam) x = iter f μ x := by
    have hstep : μ + k = (μ + k % lam) + (k / lam) * lam := by
      have : (k / lam) * lam = lam * (k / lam) := Nat.mul_comm _ _
      omega
    rw [← hrec, hstep]
    exact (iter_add_mul_period f x μ lam hep (k / lam) (μ + k % lam) (by omega)).symm
  by_cases hzero : k % lam = 0
  · exact Nat.dvd_of_mod_eq_zero hzero
  · exfalso
    exact hmin.2 (k % lam) (by omega) hmod_lt hshift

end Algorithms.FloydCycleDetection

#print axioms Algorithms.FloydCycleDetection.pigeonhole_fin
#print axioms Algorithms.FloydCycleDetection.fin_eventually_periodic
#print axioms Algorithms.FloydCycleDetection.floyd_meeting
#print axioms Algorithms.FloydCycleDetection.floyd_cycle_entry_recovery
#print axioms Algorithms.FloydCycleDetection.floyd_meeting_dvd_period
