/-!
# Binary Search: Correctness and O(log n) Query Complexity

Formalization of binary search on a monotone function `f : Nat → Nat` over a
half-open interval `[lo, hi)`, equipped with an explicit comparison counter.

We prove:
1. **Soundness** (`binarySearch_sound`): if binary search returns `some idx`,
   then `lo ≤ idx`, `idx < hi`, and `f idx = target`.
2. **Completeness** (`binarySearch_complete`): if `f` is monotone on `[lo, hi)`
   and `target` appears in `[lo, hi)`, then binary search returns `some idx`
   with `lo ≤ idx < hi` and `f idx = target`.
3. **Logarithmic Query Complexity** (`binarySearch_steps_exp_bound`,
   `binarySearch_steps_le_log2`): for `lo < hi`, the number of probes `s`
   satisfies `2 ^ s ≤ 2 * (hi - lo)` and `s ≤ log2 (hi - lo) + 1`.
-/

namespace Algorithms.BinarySearch

/-- A function `f : Nat → Nat` is monotone (non-decreasing) on `[lo, hi)`. -/
def MonotoneOn (f : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i ≤ j → j < hi → f i ≤ f j

/-- Floor of base-2 logarithm for natural numbers (`log2 0 = 0`, `log2 1 = 0`,
`log2 n = log2 (n / 2) + 1` for `n ≥ 2`). -/
def log2 (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else log2 (n / 2) + 1
termination_by n
decreasing_by omega

theorem log2_mono : ∀ {a b : Nat}, a ≤ b → log2 a ≤ log2 b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    unfold log2
    split
    · omega
    · split
      · omega
      · have hlt : a / 2 < a := by omega
        have hle : a / 2 ≤ b / 2 := by omega
        have hrec := ih (a / 2) hlt hle
        omega

/-- Binary search for `target` in `f` over `[lo, hi)`.
Returns `(result, steps)` where `result : Option Nat` is the found index (if any)
and `steps : Nat` is the exact number of probes made to `f`. -/
def binarySearch (f : Nat → Nat) (target lo hi : Nat) : Option Nat × Nat :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if f mid = target then
      (some mid, 1)
    else if f mid < target then
      let res := binarySearch f target (mid + 1) hi
      (res.1, res.2 + 1)
    else
      let res := binarySearch f target lo mid
      (res.1, res.2 + 1)
  else
    (none, 0)
termination_by hi - lo
decreasing_by all_goals omega

/-- **Soundness**: whenever binary search returns `some idx`, the index lies in
`[lo, hi)` and satisfies `f idx = target`. Does not require monotonicity. -/
theorem binarySearch_sound (f : Nat → Nat) (target lo hi idx : Nat)
    (hres : (binarySearch f target lo hi).1 = some idx) :
    lo ≤ idx ∧ idx < hi ∧ f idx = target := by
  induction hn : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind n ih =>
    unfold binarySearch at hres
    split at hres
    · rename_i hlt
      dsimp only at hres
      split at hres
      · rename_i heq
        injection hres with hidx
        subst hidx
        refine ⟨by omega, by omega, heq⟩
      · split at hres
        · have hsub : hi - (lo + (hi - lo) / 2 + 1) < n := by omega
          have hrec := ih (hi - (lo + (hi - lo) / 2 + 1)) hsub (lo + (hi - lo) / 2 + 1) hi hres rfl
          exact ⟨by omega, hrec.2.1, hrec.2.2⟩
        · have hsub : lo + (hi - lo) / 2 - lo < n := by omega
          have hrec := ih (lo + (hi - lo) / 2 - lo) hsub lo (lo + (hi - lo) / 2) hres rfl
          exact ⟨hrec.1, by omega, hrec.2.2⟩
    · simp at hres

/-- **Completeness**: if `f` is monotone on `[lo, hi)` and `target` occurs at some
index in `[lo, hi)`, then binary search returns `some idx` with `lo ≤ idx < hi`
and `f idx = target`. -/
theorem binarySearch_complete (f : Nat → Nat) (target lo hi : Nat)
    (hmono : MonotoneOn f lo hi)
    (hex : ∃ i, lo ≤ i ∧ i < hi ∧ f i = target) :
    ∃ idx, (binarySearch f target lo hi).1 = some idx ∧ lo ≤ idx ∧ idx < hi ∧ f idx = target := by
  induction hn : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind n ih =>
    rcases hex with ⟨i, hlo, hhi, hfi⟩
    have hlt : lo < hi := by omega
    unfold binarySearch
    simp only [hlt, ↓reduceDIte]
    let mid := lo + (hi - lo) / 2
    have hmid_lo : lo ≤ mid := by omega
    have hmid_hi : mid < hi := by omega
    split
    · rename_i heq
      exact ⟨mid, rfl, hmid_lo, hmid_hi, heq⟩
    · rename_i hne
      split
      · rename_i hlt_val
        have hi_gt_mid : mid < i := by
          cases Nat.lt_or_ge mid i with
          | inl h => exact h
          | inr hle =>
            have hfm := hmono i mid hlo hle hmid_hi
            dsimp only [mid] at hfm
            omega
        have hmono_right : MonotoneOn f (mid + 1) hi := by
          intro a b ha hab hb
          exact hmono a b (by omega) hab hb
        have hsub : hi - (mid + 1) < n := by omega
        obtain ⟨idx, hres, h1, h2, h3⟩ :=
          ih (hi - (mid + 1)) hsub (mid + 1) hi hmono_right ⟨i, by omega, hhi, hfi⟩ rfl
        exact ⟨idx, hres, by omega, h2, h3⟩
      · rename_i hnot_lt
        have hgt_val : target < f mid := by
          dsimp only [mid]
          omega
        have hi_lt_mid : i < mid := by
          cases Nat.lt_or_ge i mid with
          | inl h => exact h
          | inr hge =>
            have hfm := hmono mid i hmid_lo hge hhi
            omega
        have hmono_left : MonotoneOn f lo mid := by
          intro a b ha hab hb
          exact hmono a b ha hab (by omega)
        have hsub : mid - lo < n := by omega
        obtain ⟨idx, hres, h1, h2, h3⟩ :=
          ih (mid - lo) hsub lo mid hmono_left ⟨i, hlo, hi_lt_mid, hfi⟩ rfl
        exact ⟨idx, hres, h1, by omega, h3⟩

/-- **Exact characterization of failure**: on a monotone range, binary search
returns `none` if and only if `target` does not occur in `[lo, hi)`. -/
theorem binarySearch_none_iff (f : Nat → Nat) (target lo hi : Nat)
    (hmono : MonotoneOn f lo hi) :
    (binarySearch f target lo hi).1 = none ↔ ∀ i, lo ≤ i → i < hi → f i ≠ target := by
  constructor
  · intro hnone i hlo hhi hfi
    obtain ⟨idx, hsome, _⟩ := binarySearch_complete f target lo hi hmono ⟨i, hlo, hhi, hfi⟩
    rw [hnone] at hsome
    cases hsome
  · intro habsent
    cases hres : (binarySearch f target lo hi).1 with
    | none => rfl
    | some idx =>
      have ⟨h1, h2, h3⟩ := binarySearch_sound f target lo hi idx hres
      exact absurd h3 (habsent idx h1 h2)

/-- **Exponential step bound**: for any non-empty interval `[lo, hi)`, the number
of probes `s` satisfies `2 ^ s ≤ 2 * (hi - lo)`. -/
theorem binarySearch_steps_exp_bound (f : Nat → Nat) (target lo hi : Nat)
    (hlt : lo < hi) :
    2 ^ (binarySearch f target lo hi).2 ≤ 2 * (hi - lo) := by
  induction hn : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind n ih =>
    unfold binarySearch
    simp only [hlt, ↓reduceDIte]
    let mid := lo + (hi - lo) / 2
    split
    · show 2 ^ 1 ≤ 2 * n
      omega
    · split
      · show 2 ^ ((binarySearch f target (mid + 1) hi).2 + 1) ≤ 2 * n
        by_cases hsub_pos : mid + 1 < hi
        · have hsub_lt : hi - (mid + 1) < n := by omega
          have hrec := ih (hi - (mid + 1)) hsub_lt (mid + 1) hi hsub_pos rfl
          have hhalf : 2 * (hi - (mid + 1)) ≤ n := by omega
          calc
            2 ^ ((binarySearch f target (mid + 1) hi).2 + 1)
                = 2 * 2 ^ (binarySearch f target (mid + 1) hi).2 := by
                  rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ 2 * (2 * (hi - (mid + 1))) := Nat.mul_le_mul_left 2 hrec
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 hhalf
        · unfold binarySearch
          simp only [hsub_pos, ↓reduceDIte]
          show 2 ^ (0 + 1) ≤ 2 * n
          omega
      · show 2 ^ ((binarySearch f target lo mid).2 + 1) ≤ 2 * n
        by_cases hsub_pos : lo < mid
        · have hsub_lt : mid - lo < n := by omega
          have hrec := ih (mid - lo) hsub_lt lo mid hsub_pos rfl
          have hhalf : 2 * (mid - lo) ≤ n := by omega
          calc
            2 ^ ((binarySearch f target lo mid).2 + 1)
                = 2 * 2 ^ (binarySearch f target lo mid).2 := by
                  rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ 2 * (2 * (mid - lo)) := Nat.mul_le_mul_left 2 hrec
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 hhalf
        · unfold binarySearch
          simp only [hsub_pos, ↓reduceDIte]
          show 2 ^ (0 + 1) ≤ 2 * n
          omega

/-- **Logarithmic step bound**: for any non-empty interval `[lo, hi)`, binary search
performs at most `log2 (hi - lo) + 1` probes. -/
theorem binarySearch_steps_le_log2 (f : Nat → Nat) (target lo hi : Nat)
    (hlt : lo < hi) :
    (binarySearch f target lo hi).2 ≤ log2 (hi - lo) + 1 := by
  induction hn : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind n ih =>
    unfold binarySearch
    simp only [hlt, ↓reduceDIte]
    let mid := lo + (hi - lo) / 2
    split
    · show 1 ≤ log2 n + 1
      omega
    · split
      · show (binarySearch f target (mid + 1) hi).2 + 1 ≤ log2 n + 1
        by_cases hsub_pos : mid + 1 < hi
        · have hsub_lt : hi - (mid + 1) < n := by omega
          have hrec := ih (hi - (mid + 1)) hsub_lt (mid + 1) hi hsub_pos rfl
          have hge2 : ¬ (n ≤ 1) := by omega
          have hlog_step : log2 n = log2 (n / 2) + 1 := by
            conv => lhs; unfold log2
            simp only [hge2, ↓reduceDIte]
          have hmono := log2_mono (a := hi - (mid + 1)) (b := n / 2) (by omega)
          omega
        · unfold binarySearch
          simp only [hsub_pos, ↓reduceDIte]
          show 0 + 1 ≤ log2 n + 1
          omega
      · show (binarySearch f target lo mid).2 + 1 ≤ log2 n + 1
        by_cases hsub_pos : lo < mid
        · have hsub_lt : mid - lo < n := by omega
          have hrec := ih (mid - lo) hsub_lt lo mid hsub_pos rfl
          have hge2 : ¬ (n ≤ 1) := by omega
          have hlog_step : log2 n = log2 (n / 2) + 1 := by
            conv => lhs; unfold log2
            simp only [hge2, ↓reduceDIte]
          have hmono := log2_mono (a := mid - lo) (b := n / 2) (by omega)
          omega
        · unfold binarySearch
          simp only [hsub_pos, ↓reduceDIte]
          show 0 + 1 ≤ log2 n + 1
          omega

#print axioms binarySearch_sound
#print axioms binarySearch_complete
#print axioms binarySearch_none_iff
#print axioms binarySearch_steps_exp_bound
#print axioms binarySearch_steps_le_log2

end Algorithms.BinarySearch
