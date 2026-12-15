/-
  Theorem 62: Fenwick Tree (Binary Indexed Tree) — Prefix-Sum & Point-Update Correctness
  (Fenwick 1994)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.FenwickTree

/-! ### Lowest Set Bit, Trailing Zeros, Popcount, and Bit Length -/

/-- Lowest set bit of `n` (returns `0` for `n = 0`, `1` for odd `n`, `2 * lsb (n / 2)` for even `n > 0`). -/
def lsb (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 1 then 1
  else 2 * lsb (n / 2)
termination_by n

/-- Number of trailing zero bits of `n` (`0` for `n = 0` or odd `n`). -/
def tz (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 1 then 0
  else tz (n / 2) + 1
termination_by n

/-- Number of set bits (Hamming weight) of `n`. -/
def popcount (n : Nat) : Nat :=
  if n = 0 then 0
  else (n % 2) + popcount (n / 2)
termination_by n

/-- Binary bit-length of `n` (`bitLength 0 = 0`, `bitLength n = ⌊log₂ n⌋ + 1` for `n > 0`). -/
def bitLength (n : Nat) : Nat :=
  if n = 0 then 0
  else bitLength (n / 2) + 1
termination_by n

theorem lsb_zero : lsb 0 = 0 := by
  unfold lsb; simp

theorem lsb_odd (k : Nat) : lsb (2 * k + 1) = 1 := by
  unfold lsb; simp

theorem lsb_double (k : Nat) : lsb (2 * k) = 2 * lsb k := by
  by_cases hk : k = 0
  · subst hk; simp [lsb_zero]
  · conv => lhs; unfold lsb
    have hne : 2 * k ≠ 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp [hne, hdiv]

theorem lsb_eq_pow_tz (n : Nat) (hn : 0 < n) : lsb n = 2 ^ tz n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hne : n ≠ 0 := by omega
    conv => lhs; unfold lsb
    conv => rhs; unfold tz
    simp only [hne, ↓reduceIte]
    split
    · simp
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      rw [ih (n / 2) hdiv_lt hdiv_pos, Nat.pow_succ]
      omega

theorem lsb_pos {n : Nat} (hn : 0 < n) : 0 < lsb n := by
  rw [lsb_eq_pow_tz n hn]
  exact Nat.two_pow_pos (tz n)

theorem lsb_le (n : Nat) : lsb n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [lsb_zero]
    · unfold lsb
      simp only [h0, ↓reduceIte]
      split
      · omega
      · have h1 := ih (n / 2) (by omega)
        omega

theorem lsb_dvd (n : Nat) : lsb n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [lsb_zero]
    · unfold lsb
      simp only [h0, ↓reduceIte]
      split
      · exact Nat.one_dvd n
      · rename_i heven
        rcases ih (n / 2) (by omega) with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.mul_assoc, ← hq]
        omega

/-- Every positive `n` is an odd multiple of `lsb n`: `n / lsb n` is odd. -/
theorem div_lsb_odd (n : Nat) (hn : 0 < n) : (n / lsb n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hne : n ≠ 0 := by omega
    conv => lhs; arg 1; arg 2; unfold lsb
    simp only [hne, ↓reduceIte]
    split
    · rename_i hodd
      simpa using hodd
    · rename_i heven
      have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      have h2 : 2 * (n / 2) = n := by omega
      have hdiv_eq : 2 * (n / 2) / (2 * lsb (n / 2)) = (n / 2) / lsb (n / 2) :=
        Nat.mul_div_mul_left (n / 2) (lsb (n / 2)) (by omega)
      rw [h2] at hdiv_eq
      rw [hdiv_eq]
      exact ih (n / 2) hdiv_lt hdiv_pos

theorem two_mul_lsb_dvd_add_lsb (k : Nat) (hk : 0 < k) :
    2 * lsb k ∣ k + lsb k := by
  rcases lsb_dvd k with ⟨q, hq⟩
  have hpos : 0 < lsb k := lsb_pos hk
  have hq_eq : q = k / lsb k := by
    calc q = lsb k * q / lsb k := (Nat.mul_div_cancel_left q hpos).symm
      _ = k / lsb k := by rw [← hq]
  have hq_odd : q % 2 = 1 := by
    rw [hq_eq]; exact div_lsb_odd k hk
  refine ⟨(q + 1) / 2, ?_⟩
  have hq1 : 2 * ((q + 1) / 2) = q + 1 := by omega
  calc k + lsb k = lsb k * q + lsb k := by congr 1
    _ = lsb k * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = lsb k * (2 * ((q + 1) / 2)) := by rw [hq1]
    _ = 2 * lsb k * ((q + 1) / 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (lsb k) 2]

/-- Adding `lsb k` to `k > 0` at least doubles the lowest set bit. -/
theorem two_mul_lsb_le_lsb_add (k : Nat) (hk : 0 < k) :
    2 * lsb k ≤ lsb (k + lsb k) := by
  have hdvd : 2 * lsb k ∣ k + lsb k := two_mul_lsb_dvd_add_lsb k hk
  have hpos : 0 < k + lsb k := by omega
  have hlsb_k : lsb k = 2 ^ tz k := lsb_eq_pow_tz k hk
  have hlsb_ks : lsb (k + lsb k) = 2 ^ tz (k + lsb k) := lsb_eq_pow_tz (k + lsb k) hpos
  rw [hlsb_ks]
  suffices htz : tz k + 1 ≤ tz (k + lsb k) by
    calc 2 * lsb k = 2 * 2 ^ tz k := by rw [hlsb_k]
      _ = 2 ^ (tz k + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ tz (k + lsb k) := Nat.pow_le_pow_right (by omega) htz
  cases Nat.lt_or_ge (tz (k + lsb k)) (tz k + 1) with
  | inr hle => exact hle
  | inl hlt =>
    have hle : tz (k + lsb k) + 1 ≤ tz k + 1 := by omega
    have hpow_dvd : 2 ^ (tz (k + lsb k) + 1) ∣ 2 ^ (tz k + 1) :=
      Nat.pow_dvd_pow 2 hle
    have h2pow : 2 ^ (tz k + 1) = 2 * lsb k := by rw [Nat.pow_succ, hlsb_k]; omega
    rw [h2pow] at hpow_dvd
    have hdvd2 : 2 ^ (tz (k + lsb k) + 1) ∣ k + lsb k :=
      Nat.dvd_trans hpow_dvd hdvd
    rcases hdvd2 with ⟨m, hm⟩
    have hodd := div_lsb_odd (k + lsb k) hpos
    rw [hlsb_ks] at hodd
    have hdiv : (k + lsb k) / 2 ^ tz (k + lsb k) = 2 * m := by
      calc (k + lsb k) / 2 ^ tz (k + lsb k)
          = (2 ^ (tz (k + lsb k) + 1) * m) / 2 ^ tz (k + lsb k) := by rw [← hm]
        _ = (2 ^ tz (k + lsb k) * (2 * m)) / 2 ^ tz (k + lsb k) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
        _ = 2 * m := Nat.mul_div_cancel_left (2 * m) (Nat.two_pow_pos _)
    omega

theorem tz_lt_tz_add_lsb (k : Nat) (hk : 0 < k) :
    tz k < tz (k + lsb k) := by
  have h := two_mul_lsb_le_lsb_add k hk
  have hpos : 0 < k + lsb k := by omega
  have h1 : 2 ^ (tz k + 1) ≤ 2 ^ tz (k + lsb k) := by
    calc 2 ^ (tz k + 1) = 2 * 2 ^ tz k := by rw [Nat.pow_succ]; omega
      _ = 2 * lsb k := by rw [← lsb_eq_pow_tz k hk]
      _ ≤ lsb (k + lsb k) := h
      _ = 2 ^ tz (k + lsb k) := lsb_eq_pow_tz (k + lsb k) hpos
  cases Nat.lt_or_ge (tz k) (tz (k + lsb k)) with
  | inl hlt => exact hlt
  | inr hge =>
    have h2 : 2 ^ tz (k + lsb k) ≤ 2 ^ tz k := Nat.pow_le_pow_right (by omega) hge
    have h3 : 0 < 2 ^ tz k := Nat.two_pow_pos (tz k)
    rw [Nat.pow_succ] at h1
    omega

/-! ### Prefix Sums & Fenwick Tree Invariant -/

/-- 1-indexed prefix sum `∑_{j=1}^{k} a j`. -/
def prefixSum (a : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => prefixSum a k + a (k + 1)

/-- Range sum over the half-open interval `(lo, hi]`, equal to `∑_{j = lo+1}^{hi} a j` for `lo ≤ hi`. -/
def rangeSum (a : Nat → Int) (lo hi : Nat) : Int :=
  prefixSum a hi - prefixSum a lo

/-- Fenwick tree invariant: for every `1 ≤ i ≤ n`, `bit i` stores `∑_{j ∈ (i - lsb i, i]} a j`. -/
def IsFenwick (n : Nat) (a : Nat → Int) (bit : Nat → Int) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → bit i = rangeSum a (i - lsb i) i

/-- Fenwick prefix query: accumulates `bit i` while stepping `i ↦ i - lsb i`. -/
def prefixQuery (bit : Nat → Int) (i : Nat) : Int :=
  if i = 0 then 0
  else bit i + prefixQuery bit (i - lsb i)
termination_by i
decreasing_by
  have h1 : 0 < lsb i := lsb_pos (by omega)
  have h2 : lsb i ≤ i := lsb_le i
  omega

/-- Point update on the underlying 1-indexed array `a`. -/
def arrayAdd (a : Nat → Int) (idx : Nat) (delta : Int) : Nat → Int :=
  fun j => if j = idx then a j + delta else a j

/-- Fenwick point update: adds `delta` to `bit k` and steps `k ↦ k + lsb k` while `k ≤ n`. -/
def pointAdd (bit : Nat → Int) (n k : Nat) (delta : Int) : Nat → Int :=
  if k = 0 ∨ n < k then bit
  else
    let bit' := fun j => if j = k then bit j + delta else bit j
    pointAdd bit' n (k + lsb k) delta
termination_by n + 1 - k
decreasing_by
  have hpos : 0 < lsb k := lsb_pos (by omega)
  omega

/-! ### Theorem 1: Prefix-Query Exactness -/

/-- **Prefix-Query Exactness**: Under the Fenwick invariant, `prefixQuery bit i`
    equals `∑_{j=1}^{i} a j` for every `i ≤ n`. -/
theorem prefixQuery_correct {n : Nat} {a bit : Nat → Int}
    (hinv : IsFenwick n a bit) (i : Nat) (hi : i ≤ n) :
    prefixQuery bit i = prefixSum a i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold prefixQuery
    split
    · rename_i h0
      subst h0; rfl
    · rename_i hne
      have hpos : 0 < i := by omega
      have hlsb_pos : 0 < lsb i := lsb_pos hpos
      have hlsb_le : lsb i ≤ i := lsb_le i
      have hlt : i - lsb i < i := by omega
      have hle_n : i - lsb i ≤ n := by omega
      rw [ih (i - lsb i) hlt hle_n]
      rw [hinv i (by omega) hi]
      unfold rangeSum
      omega

/-! ### Theorem 2: Point-Update Characterization & Invariance -/

/-- Index `j` covers `idx` in the Fenwick tree iff `idx ∈ (j - lsb j, j]`. -/
abbrev Covers (j idx : Nat) : Prop :=
  j - lsb j < idx ∧ idx ≤ j

/-- Key helper: if `j - lsb j < m < j` with `0 < m`, then `tz m < tz j`. -/
private theorem tz_lt_of_covers_lt {m j : Nat} (hm : 0 < m) (hlo : j - lsb j < m) (hmlt : m < j) :
    tz m < tz j := by
  have hj : 0 < j := by omega
  cases Nat.lt_or_ge (tz m) (tz j) with
  | inl hlt => exact hlt
  | inr hge =>
    have hdvd_pow : 2 ^ tz j ∣ 2 ^ tz m := Nat.pow_dvd_pow 2 hge
    rw [← lsb_eq_pow_tz j hj, ← lsb_eq_pow_tz m hm] at hdvd_pow
    have hdvd_m : lsb j ∣ m := Nat.dvd_trans hdvd_pow (lsb_dvd m)
    rcases hdvd_m with ⟨qm, hqm⟩
    rcases lsb_dvd j with ⟨qj, hqj⟩
    have hqlt : qm < qj := by
      cases Nat.lt_or_ge qm qj with
      | inl h => exact h
      | inr h =>
        have : lsb j * qj ≤ lsb j * qm := Nat.mul_le_mul_left (lsb j) h
        omega
    have hle' : lsb j * (qm + 1) ≤ lsb j * qj := Nat.mul_le_mul_left (lsb j) (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle'
    omega

/-- Key bitwise/arithmetic characterization of Fenwick update traversal:
    for `1 ≤ k < j`, `j` covers `k` iff `j` covers `k + lsb k`. -/
theorem covers_iff_step {k j : Nat} (hk : 0 < k) (hkj : k < j) :
    Covers j k ↔ Covers j (k + lsb k) := by
  have hj : 0 < j := by omega
  have hlsb_k_pos : 0 < lsb k := lsb_pos hk
  have hlsb_j_pos : 0 < lsb j := lsb_pos hj
  constructor
  · -- (→) Assume j - lsb j < k < j. Show j - lsb j < k + lsb k ≤ j.
    intro ⟨hlo, _⟩
    refine ⟨by omega, ?_⟩
    have htz_lt : tz k < tz j := tz_lt_of_covers_lt hk hlo hkj
    have h2dvd_j : 2 * lsb k ∣ j := by
      have hpow : 2 ^ (tz k + 1) ∣ 2 ^ tz j := Nat.pow_dvd_pow 2 (by omega)
      have h2 : 2 ^ (tz k + 1) = 2 * lsb k := by
        rw [Nat.pow_succ, lsb_eq_pow_tz k hk]; omega
      rw [h2, ← lsb_eq_pow_tz j hj] at hpow
      exact Nat.dvd_trans hpow (lsb_dvd j)
    rcases two_mul_lsb_dvd_add_lsb k hk with ⟨qk, hqk⟩
    rcases h2dvd_j with ⟨qj, hqj⟩
    have hqk_le : qk ≤ qj := by
      cases Nat.lt_or_ge qj qk with
      | inr h => exact h
      | inl h =>
        have hle1 : (2 * lsb k) * (qj + 1) ≤ (2 * lsb k) * qk :=
          Nat.mul_le_mul_left (2 * lsb k) (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle1
        omega
    have := Nat.mul_le_mul_left (2 * lsb k) hqk_le
    omega
  · -- (←) Assume j - lsb j < k + lsb k ≤ j. Show j - lsb j < k ≤ j.
    intro ⟨hlo, hhi⟩
    refine ⟨?_, by omega⟩
    have hks_pos : 0 < k + lsb k := by omega
    have htz_le : tz k + 1 ≤ tz j := by
      have htz_k : tz k + 1 ≤ tz (k + lsb k) := tz_lt_tz_add_lsb k hk
      by_cases heq : j = k + lsb k
      · subst heq; exact htz_k
      · have htz_lt := tz_lt_of_covers_lt hks_pos hlo (by omega)
        omega
    have h2_dvd_j_sub : 2 * lsb k ∣ j - lsb j := by
      have hp_dvd : 2 ^ (tz k + 1) ∣ 2 ^ tz j := Nat.pow_dvd_pow 2 htz_le
      rw [Nat.pow_succ, ← lsb_eq_pow_tz k hk, ← lsb_eq_pow_tz j hj] at hp_dvd
      have h1 : 2 * lsb k ∣ lsb j := by
        rcases hp_dvd with ⟨c, hc⟩
        rw [Nat.mul_comm (lsb k) 2] at hc
        exact ⟨c, hc⟩
      rcases lsb_dvd j with ⟨qj, hqj⟩
      have hqj_pos : 1 ≤ qj := by
        cases qj with
        | zero => simp at hqj; omega
        | succ _ => omega
      have hj_sub : j - lsb j = lsb j * (qj - 1) := by
        have : lsb j * (qj - 1) + lsb j = lsb j * qj := by
          rw [← Nat.mul_add_one]
          congr 1; omega
        omega
      rw [hj_sub]
      exact Nat.dvd_trans h1 (Nat.dvd_mul_right (lsb j) (qj - 1))
    rcases h2_dvd_j_sub with ⟨q1, hq1⟩
    rcases two_mul_lsb_dvd_add_lsb k hk with ⟨q2, hq2⟩
    have hqlt : q1 < q2 := by
      cases Nat.lt_or_ge q1 q2 with
      | inl h => exact h
      | inr h =>
        have : (2 * lsb k) * q2 ≤ (2 * lsb k) * q1 := Nat.mul_le_mul_left (2 * lsb k) h
        omega
    have hle' : (2 * lsb k) * (q1 + 1) ≤ (2 * lsb k) * q2 :=
      Nat.mul_le_mul_left (2 * lsb k) (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle'
    omega

private theorem pointAdd_apply_aux (n : Nat) (delta : Int) (j : Nat) (hj : j ≤ n) :
    ∀ d bit k, d = n + 1 - k →
      pointAdd bit n k delta j =
        if 1 ≤ k ∧ Covers j k then bit j + delta else bit j := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro bit k hd
    unfold pointAdd
    by_cases hstop : k = 0 ∨ n < k
    · simp only [hstop, ↓reduceIte]
      have hnot : ¬ (1 ≤ k ∧ Covers j k) := by
        intro ⟨hk1, _, hkj⟩
        rcases hstop with rfl | hgt <;> omega
      simp [hnot]
    · simp only [hstop, ↓reduceIte]
      have hk_pos : 0 < k := by omega
      have hlsb_pos : 0 < lsb k := lsb_pos hk_pos
      have hd' : n + 1 - (k + lsb k) < d := by omega
      rw [ih (n + 1 - (k + lsb k)) hd' _ (k + lsb k) rfl]
      by_cases hjk : j = k
      · subst hjk
        have hnot_next : ¬ (1 ≤ j + lsb j ∧ Covers j (j + lsb j)) := by
          intro ⟨_, _, hle⟩; omega
        have hcov_self : 1 ≤ j ∧ Covers j j := ⟨by omega, by omega, Nat.le_refl j⟩
        simp only [↓reduceIte]
        split
        · exact absurd ‹_› hnot_next
        · rfl
      · simp only [hjk, ↓reduceIte]
        split
        · rename_i h1
          split
          · rfl
          · rename_i h2
            have hkj : k < j := by rcases h1 with ⟨_, _, hle⟩; omega
            have hiff := covers_iff_step hk_pos hkj
            exact absurd ⟨by omega, hiff.mpr h1.2⟩ h2
        · rename_i h1
          split
          · rename_i h2
            have hkj : k < j := by rcases h2 with ⟨_, _, hle⟩; omega
            have hiff := covers_iff_step hk_pos hkj
            exact absurd ⟨by omega, hiff.mp h2.2⟩ h1
          · rfl

/-- Exact pointwise specification of `pointAdd`: it increments `bit j` by `delta`
    if and only if `j ≤ n` and `j` covers `k` (`j - lsb j < k ≤ j`). -/
theorem pointAdd_apply (bit : Nat → Int) (n k : Nat) (delta : Int) (j : Nat) (hj : j ≤ n) :
    pointAdd bit n k delta j =
      if 1 ≤ k ∧ Covers j k then bit j + delta else bit j :=
  pointAdd_apply_aux n delta j hj (n + 1 - k) bit k rfl

theorem prefixSum_arrayAdd (a : Nat → Int) (idx : Nat) (delta : Int) (k : Nat) :
    prefixSum (arrayAdd a idx delta) k =
      if 1 ≤ idx ∧ idx ≤ k then prefixSum a k + delta else prefixSum a k := by
  induction k with
  | zero =>
    simp [prefixSum]
    intro h1 h2; omega
  | succ k ih =>
    simp only [prefixSum, ih, arrayAdd]
    by_cases heq : k + 1 = idx
    · subst heq
      have h1 : 1 ≤ k + 1 := by omega
      have h2 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
      simp [h1]
      omega
    · simp only [heq, ↓reduceIte]
      have hiff : (1 ≤ idx ∧ idx ≤ k + 1) ↔ (1 ≤ idx ∧ idx ≤ k) := by omega
      by_cases h : 1 ≤ idx ∧ idx ≤ k
      · have h' : 1 ≤ idx ∧ idx ≤ k + 1 := hiff.mpr h
        simp [h, h']; omega
      · have h' : ¬ (1 ≤ idx ∧ idx ≤ k + 1) := fun x => h (hiff.mp x)
        simp [h, h']

theorem rangeSum_arrayAdd (a : Nat → Int) (idx : Nat) (delta : Int) (j : Nat) (hj : 1 ≤ j) :
    rangeSum (arrayAdd a idx delta) (j - lsb j) j =
      if 1 ≤ idx ∧ Covers j idx then rangeSum a (j - lsb j) j + delta
      else rangeSum a (j - lsb j) j := by
  unfold rangeSum
  rw [prefixSum_arrayAdd, prefixSum_arrayAdd]
  split <;> split <;> split <;> first | omega | (exfalso; grind)

/-- **Point-Update Invariance**: Updating `bit` via `pointAdd bit n idx delta`
    preserves `IsFenwick` for the updated array `arrayAdd a idx delta`. -/
theorem pointAdd_preserves_isFenwick {n : Nat} {a bit : Nat → Int}
    (hinv : IsFenwick n a bit) (idx : Nat) (delta : Int) :
    IsFenwick n (arrayAdd a idx delta) (pointAdd bit n idx delta) := by
  intro j hj1 hjn
  rw [pointAdd_apply bit n idx delta j hjn]
  rw [rangeSum_arrayAdd a idx delta j hj1]
  rw [hinv j hj1 hjn]

/-! ### Theorem 3: Logarithmic Step Bounds -/

/-- Step count of `prefixQuery`. -/
def prefixQuerySteps (i : Nat) : Nat :=
  if i = 0 then 0
  else 1 + prefixQuerySteps (i - lsb i)
termination_by i
decreasing_by
  have h1 : 0 < lsb i := lsb_pos (by omega)
  have h2 : lsb i ≤ i := lsb_le i
  omega

/-- Step count of `pointAdd`. -/
def pointAddSteps (n k : Nat) : Nat :=
  if k = 0 ∨ n < k then 0
  else 1 + pointAddSteps n (k + lsb k)
termination_by n + 1 - k
decreasing_by
  have hpos : 0 < lsb k := lsb_pos (by omega)
  omega

theorem popcount_sub_lsb (i : Nat) (hi : 0 < i) :
    popcount (i - lsb i) + 1 = popcount i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hne : i ≠ 0 := by omega
    conv => rhs; unfold popcount
    simp only [hne, ↓reduceIte]
    by_cases hodd : i % 2 = 1
    · have hlsb : lsb i = 1 := by
        unfold lsb; simp [hne, hodd]
      rw [hlsb]
      by_cases hi1 : i = 1
      · subst hi1; unfold popcount; simp
      · have hne1 : i - 1 ≠ 0 := by omega
        conv => lhs; arg 1; unfold popcount
        simp only [hne1, ↓reduceIte]
        have hm : (i - 1) % 2 = 0 := by omega
        have hd : (i - 1) / 2 = i / 2 := by omega
        rw [hm, hd, hodd]; omega
    · have hlsb : lsb i = 2 * lsb (i / 2) := by
        conv => lhs; unfold lsb
        simp [hne, hodd]
      have hdiv_pos : 0 < i / 2 := by omega
      have hlsb_le : lsb (i / 2) ≤ i / 2 := lsb_le (i / 2)
      have hih := ih (i / 2) (by omega) hdiv_pos
      have hm : i % 2 = 0 := by omega
      rw [hm, Nat.zero_add, ← hih, hlsb]
      by_cases hsub0 : i - 2 * lsb (i / 2) = 0
      · rw [hsub0]
        have hdiv0 : i / 2 - lsb (i / 2) = 0 := by omega
        rw [hdiv0]
      · conv => lhs; arg 1; unfold popcount
        simp only [hsub0, ↓reduceIte]
        have hm2 : (i - 2 * lsb (i / 2)) % 2 = 0 := by omega
        have hd2 : (i - 2 * lsb (i / 2)) / 2 = i / 2 - lsb (i / 2) := by omega
        rw [hm2, hd2]; omega

theorem prefixQuerySteps_eq_popcount (i : Nat) :
    prefixQuerySteps i = popcount i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold prefixQuerySteps
    by_cases h0 : i = 0
    · subst h0; unfold popcount; simp
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < i := by omega
      have hlsb_pos : 0 < lsb i := lsb_pos hpos
      have hlsb_le : lsb i ≤ i := lsb_le i
      rw [ih (i - lsb i) (by omega)]
      have hpc := popcount_sub_lsb i hpos
      omega

theorem popcount_le_bitLength (n : Nat) : popcount n ≤ bitLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold popcount bitLength
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h1 := ih (n / 2) (by omega)
      omega

theorem bitLength_mono {a b : Nat} (h : a ≤ b) : bitLength a ≤ bitLength b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha : a = 0
    · subst ha; unfold bitLength; simp
    · have hb : b ≠ 0 := by omega
      conv => lhs; unfold bitLength
      conv => rhs; unfold bitLength
      simp only [ha, hb, ↓reduceIte]
      have h1 := ih (b / 2) (by omega) (a := a / 2) (by omega)
      omega

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLength
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have h1 := ih (n / 2) (by omega)
      rw [Nat.pow_succ]
      omega

theorem tz_lt_bitLength {k n : Nat} (hk : 0 < k) (hkn : k ≤ n) :
    tz k < bitLength n := by
  have h1 : 2 ^ tz k ≤ k := by rw [← lsb_eq_pow_tz k hk]; exact lsb_le k
  have h2 : n < 2 ^ bitLength n := lt_two_pow_bitLength n
  cases Nat.lt_or_ge (tz k) (bitLength n) with
  | inl hlt => exact hlt
  | inr hge =>
    have h3 : 2 ^ bitLength n ≤ 2 ^ tz k := Nat.pow_le_pow_right (by omega) hge
    omega

/-- **Logarithmic Step Bound for `prefixQuery`**: `prefixQuery` takes at most `bitLength n + 1` steps
    (in fact `≤ bitLength n`) for all `i ≤ n`. -/
theorem prefixQuerySteps_le (i n : Nat) (hi : i ≤ n) :
    prefixQuerySteps i ≤ bitLength n + 1 := by
  rw [prefixQuerySteps_eq_popcount]
  have h1 := popcount_le_bitLength i
  have h2 := bitLength_mono hi
  omega

private theorem pointAddSteps_le_sub (n : Nat) :
    ∀ d k, d = bitLength n - tz k → pointAddSteps n k ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hd
    unfold pointAddSteps
    by_cases hstop : k = 0 ∨ n < k
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      have hk : 0 < k := by omega
      have hkn : k ≤ n := by omega
      have htz_lt : tz k < bitLength n := tz_lt_bitLength hk hkn
      have htz_inc : tz k < tz (k + lsb k) := tz_lt_tz_add_lsb k hk
      have hd' : bitLength n - tz (k + lsb k) < d := by omega
      have hrec := ih (bitLength n - tz (k + lsb k)) hd' (k + lsb k) rfl
      omega

/-- **Logarithmic Step Bound for `pointAdd`**: `pointAdd` takes at most `bitLength n + 1` steps
    (in fact `≤ bitLength n`). -/
theorem pointAddSteps_le (n k : Nat) :
    pointAddSteps n k ≤ bitLength n + 1 := by
  have h := pointAddSteps_le_sub n (bitLength n - tz k) k rfl
  omega

#print axioms prefixQuery_correct
#print axioms covers_iff_step
#print axioms pointAdd_apply
#print axioms pointAdd_preserves_isFenwick
#print axioms prefixQuerySteps_le
#print axioms pointAddSteps_le

end Algorithms.FenwickTree
