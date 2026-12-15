namespace Algorithms.KasaiLCP

/-- Strict lexicographic order on strings over `Nat`. -/
inductive lexLt : List Nat → List Nat → Prop
  | nil_cons (b : Nat) (v : List Nat) : lexLt [] (b :: v)
  | head_lt {a b : Nat} (u v : List Nat) (h : a < b) : lexLt (a :: u) (b :: v)
  | head_eq (a : Nat) {u v : List Nat} (h : lexLt u v) : lexLt (a :: u) (a :: v)

theorem lexLt_irrefl : ∀ u : List Nat, ¬ lexLt u u
  | [], h => nomatch h
  | a :: u, h => by
    cases h with
    | head_lt _ _ hlt => exact Nat.lt_irrefl a hlt
    | head_eq _ h' => exact lexLt_irrefl u h'

theorem lexLt_trans : ∀ {u v w : List Nat}, lexLt u v → lexLt v w → lexLt u w
  | _, _, _, .nil_cons _ _, .head_lt _ _ _ => .nil_cons _ _
  | _, _, _, .nil_cons _ _, .head_eq _ _ => .nil_cons _ _
  | _, _, _, .head_lt _ _ h1, .head_lt _ _ h2 => .head_lt _ _ (Nat.lt_trans h1 h2)
  | _, _, _, .head_lt _ _ h1, .head_eq _ _ => .head_lt _ _ h1
  | _, _, _, .head_eq _ _, .head_lt _ _ h2 => .head_lt _ _ h2
  | _, _, _, .head_eq a h1, .head_eq _ h2 => .head_eq a (lexLt_trans h1 h2)

/-- Length of the longest common prefix of two strings. -/
def lcp : List Nat → List Nat → Nat
  | a :: u, b :: v => if a = b then lcp u v + 1 else 0
  | _, _ => 0

theorem lcp_comm : ∀ u v : List Nat, lcp u v = lcp v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    simp only [lcp]
    by_cases h : a = b
    · subst h; simp [lcp_comm u v]
    · have h' : b ≠ a := fun heq => h heq.symm
      simp [h, h']

theorem lcp_le_left : ∀ u v : List Nat, lcp u v ≤ u.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: u, b :: v => by
    simp only [lcp, List.length_cons]
    by_cases h : a = b
    · simp only [h, ↓reduceIte]
      have := lcp_le_left u v
      omega
    · simp [h]

theorem lcp_le_right (u v : List Nat) : lcp u v ≤ v.length := by
  rw [lcp_comm]
  exact lcp_le_left v u

/-- **Three-String LCP Identity:** For any three lexicographically ordered strings
`u < v < w`, `lcp u w = min (lcp u v) (lcp v w)`. -/
theorem lcp_eq_min_of_lexLt :
    ∀ {u v w : List Nat}, lexLt u v → lexLt v w → lcp u w = min (lcp u v) (lcp v w)
  | _, _, _, .nil_cons _ _, .head_lt _ _ _ => by simp [lcp]
  | _, _, _, .nil_cons _ _, .head_eq _ _ => by simp [lcp]
  | _, _, _, .head_lt _ _ h1, .head_lt _ _ h2 => by
    have h1ne : _ ≠ _ := Nat.ne_of_lt h1
    have h3ne : _ ≠ _ := Nat.ne_of_lt (Nat.lt_trans h1 h2)
    simp [lcp, h1ne, h3ne]
  | _, _, _, .head_lt _ _ h1, .head_eq _ _ => by
    have h1ne : _ ≠ _ := Nat.ne_of_lt h1
    simp [lcp, h1ne]
  | _, _, _, .head_eq _ _, .head_lt _ _ h2 => by
    have h2ne : _ ≠ _ := Nat.ne_of_lt h2
    simp [lcp, h2ne]
  | _, _, _, .head_eq a h1, .head_eq _ h2 => by
    simp only [lcp, ↓reduceIte]
    have ih := lcp_eq_min_of_lexLt h1 h2
    omega

theorem lcp_le_of_lexLt_left {u v w : List Nat} (h1 : lexLt u v) (h2 : lexLt v w) :
    lcp u w ≤ lcp u v := by
  rw [lcp_eq_min_of_lexLt h1 h2]
  exact Nat.min_le_left _ _

theorem lcp_le_of_lexLt_right {u v w : List Nat} (h1 : lexLt u v) (h2 : lexLt v w) :
    lcp u w ≤ lcp v w := by
  rw [lcp_eq_min_of_lexLt h1 h2]
  exact Nat.min_le_right _ _

/-- Dropping the first character decreases `lcp` by at most 1. -/
theorem lcp_sub_one_le_lcp_drop_one : ∀ u v : List Nat, lcp u v - 1 ≤ lcp (u.drop 1) (v.drop 1)
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: u, b :: v => by
    simp only [lcp, List.drop_succ_cons, List.drop_zero]
    by_cases h : a = b
    · simp [h]
    · simp [h]

/-- If `u < v` and `lcp u v ≥ 1`, then their first characters agree, so `u.drop 1 < v.drop 1`. -/
theorem lexLt_drop_one_of_lcp_pos :
    ∀ {u v : List Nat}, lexLt u v → 1 ≤ lcp u v → lexLt (u.drop 1) (v.drop 1)
  | _, _, .nil_cons _ _, hlcp => by simp [lcp] at hlcp
  | _, _, .head_lt _ _ hlt, hlcp => by
    have hne : _ ≠ _ := Nat.ne_of_lt hlt
    simp [lcp, hne] at hlcp
  | _, _, .head_eq _ h, _ => by
    simpa [List.drop_succ_cons, List.drop_zero] using h

/-- The suffix of `s` starting at index `i`. -/
def suffix (s : List Nat) (i : Nat) : List Nat :=
  s.drop i

theorem suffix_succ (s : List Nat) (i : Nat) : suffix s (i + 1) = (suffix s i).drop 1 := by
  simp only [suffix, List.drop_drop]

theorem suffix_length (s : List Nat) (i : Nat) : (suffix s i).length = s.length - i := by
  simp [suffix]

/-- A valid suffix array `SA` and its inverse `Rank` for string `s`. -/
structure ValidSuffixArray (s : List Nat) where
  SA : Fin s.length → Fin s.length
  Rank : Fin s.length → Fin s.length
  rank_sa : ∀ r : Fin s.length, Rank (SA r) = r
  sa_rank : ∀ i : Fin s.length, SA (Rank i) = i
  sorted : ∀ r₁ r₂ : Fin s.length, r₁.val < r₂.val →
    lexLt (suffix s (SA r₁).val) (suffix s (SA r₂).val)

theorem rank_lt_of_lexLt {s : List Nat} (vsa : ValidSuffixArray s)
    {i j : Fin s.length} (h : lexLt (suffix s i.val) (suffix s j.val)) :
    (vsa.Rank i).val < (vsa.Rank j).val := by
  by_cases hlt : (vsa.Rank i).val < (vsa.Rank j).val
  · exact hlt
  · exfalso
    by_cases heq : (vsa.Rank i).val = (vsa.Rank j).val
    · have hr : vsa.Rank i = vsa.Rank j := Fin.ext heq
      have hij : i = j := by
        have h1 := vsa.sa_rank i
        have h2 := vsa.sa_rank j
        rw [hr] at h1
        rw [← h1, h2]
      subst hij
      exact lexLt_irrefl _ h
    · have hgt : (vsa.Rank j).val < (vsa.Rank i).val := by omega
      have hji := vsa.sorted (vsa.Rank j) (vsa.Rank i) hgt
      rw [vsa.sa_rank j, vsa.sa_rank i] at hji
      exact lexLt_irrefl _ (lexLt_trans h hji)

/-- Adjacent LCP value `lcpAt vsa r = lcp (suffix s (SA r)) (suffix s (SA (r + 1)))`
for `r + 1 < s.length` (and `0` otherwise). -/
def lcpAt {s : List Nat} (vsa : ValidSuffixArray s) (r : Nat) : Nat :=
  if h : r + 1 < s.length then
    lcp (suffix s (vsa.SA ⟨r, by omega⟩).val) (suffix s (vsa.SA ⟨r + 1, h⟩).val)
  else
    0

theorem lcpAt_eq {s : List Nat} (vsa : ValidSuffixArray s) (r : Nat) (h : r + 1 < s.length) :
    lcpAt vsa r = lcp (suffix s (vsa.SA ⟨r, by omega⟩).val) (suffix s (vsa.SA ⟨r + 1, h⟩).val) := by
  simp [lcpAt, h]

/-- **Theorem 1 (LCP Range Minimum Lemma):** For any two ranks `a < b` in a valid
suffix array, `lcp (suffix s (SA a)) (suffix s (SA b))` is a lower bound on every
adjacent `lcpAt vsa k` for `a ≤ k < b`, and is attained by some such `k`. -/
theorem lcp_range_min {s : List Nat} (vsa : ValidSuffixArray s) :
    ∀ (d : Nat) (a b : Fin s.length), b.val = a.val + d + 1 →
      (∀ k, a.val ≤ k → k < b.val → lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA b).val) ≤ lcpAt vsa k) ∧
      (∃ k, a.val ≤ k ∧ k < b.val ∧ lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA b).val) = lcpAt vsa k)
  | 0, a, b, hd => by
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    have ha : a = ⟨a.val, a.isLt⟩ := rfl
    have hlt : a.val + 1 < s.length := by omega
    have hEq : lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA b).val) = lcpAt vsa a.val := by
      rw [lcpAt_eq vsa a.val hlt, hb]
    refine ⟨fun k hak hkb => ?_, ⟨a.val, Nat.le_refl _, by omega, hEq⟩⟩
    have hka : k = a.val := by omega
    rw [hka, hEq]
    exact Nat.le_refl _
  | d + 1, a, b, hd => by
    let m : Fin s.length := ⟨a.val + d + 1, by omega⟩
    have hm_val : m.val = a.val + d + 1 := rfl
    have hmb : b = ⟨m.val + 1, by omega⟩ := Fin.ext (by omega)
    have hmlt : m.val + 1 < s.length := by omega
    have ham : a.val < m.val := by omega
    have hmb_lt : m.val < b.val := by omega
    have hlex1 := vsa.sorted a m ham
    have hlex2 := vsa.sorted m b hmb_lt
    have hmin := lcp_eq_min_of_lexLt hlex1 hlex2
    have ih := lcp_range_min vsa d a m rfl
    have hlm : lcp (suffix s (vsa.SA m).val) (suffix s (vsa.SA b).val) = lcpAt vsa m.val := by
      rw [lcpAt_eq vsa m.val hmlt, hmb]
    constructor
    · intro k hak hkb
      rw [hmin]
      by_cases hkm : k < m.val
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih.1 k hak hkm)
      · have hkeq : k = m.val := by simp [m] at *; omega
        rw [hkeq, ← hlm]
        exact Nat.min_le_right _ _
    · by_cases hle : lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA m).val) ≤
          lcp (suffix s (vsa.SA m).val) (suffix s (vsa.SA b).val)
      · rcases ih.2 with ⟨k, hak, hkm, hkEq⟩
        refine ⟨k, hak, Nat.lt_trans hkm hmb_lt, ?_⟩
        rw [hmin, Nat.min_eq_left hle, hkEq]
      · refine ⟨m.val, Nat.le_of_lt ham, hmb_lt, ?_⟩
        have hge : lcp (suffix s (vsa.SA m).val) (suffix s (vsa.SA b).val) ≤
            lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA m).val) := by omega
        rw [hmin, Nat.min_eq_right hge, hlm]

/-- Convenient wrapper for the LCP Range Minimum Lemma without the difference parameter. -/
theorem lcp_range_min_iff {s : List Nat} (vsa : ValidSuffixArray s)
    (a b : Fin s.length) (hab : a.val < b.val) :
    (∀ k, a.val ≤ k → k < b.val → lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA b).val) ≤ lcpAt vsa k) ∧
    (∃ k, a.val ≤ k ∧ k < b.val ∧ lcp (suffix s (vsa.SA a).val) (suffix s (vsa.SA b).val) = lcpAt vsa k) :=
  lcp_range_min vsa (b.val - a.val - 1) a b (by omega)

/-- **Theorem 2 (Kasai's Key Inequality):** For any text index `i` with `i + 1 < s.length`
and `Rank i > 0`, the adjacent LCP of suffix `i + 1` satisfies
`lcpAt (Rank (i + 1) - 1) ≥ lcpAt (Rank i - 1) - 1`. -/
theorem kasai_lcp_step_bound {s : List Nat} (vsa : ValidSuffixArray s)
    (i : Nat) (hi1 : i + 1 < s.length)
    (hr : 0 < (vsa.Rank ⟨i, by omega⟩).val) :
    lcpAt vsa ((vsa.Rank ⟨i, by omega⟩).val - 1) - 1 ≤
      lcpAt vsa ((vsa.Rank ⟨i + 1, hi1⟩).val - 1) := by
  let ri : Fin s.length := vsa.Rank ⟨i, by omega⟩
  let rpred : Fin s.length := ⟨ri.val - 1, by omega⟩
  let j : Fin s.length := vsa.SA rpred
  have hrpred_succ : rpred.val + 1 < s.length := by
    have := ri.isLt; simp [rpred]; omega
  have hrpred_eq : (⟨rpred.val + 1, hrpred_succ⟩ : Fin s.length) = ri := by
    apply Fin.ext; simp [rpred]; omega
  have hlcp_i : lcpAt vsa (ri.val - 1) = lcp (suffix s j.val) (suffix s i) := by
    change lcpAt vsa rpred.val = _
    rw [lcpAt_eq vsa rpred.val hrpred_succ, hrpred_eq]
    have h1 := vsa.sa_rank ⟨i, by omega⟩
    change vsa.SA ri = ⟨i, by omega⟩ at h1
    rw [h1]
  change lcpAt vsa (ri.val - 1) - 1 ≤ _
  rw [hlcp_i]
  by_cases hsmall : lcp (suffix s j.val) (suffix s i) ≤ 1
  · omega
  · have hge2 : 2 ≤ lcp (suffix s j.val) (suffix s i) := by omega
    have hjlen : lcp (suffix s j.val) (suffix s i) ≤ (suffix s j.val).length :=
      lcp_le_left _ _
    rw [suffix_length] at hjlen
    have hj1 : j.val + 1 < s.length := by omega
    have hlex_ji : lexLt (suffix s j.val) (suffix s i) := by
      have hlt : rpred.val < ri.val := by simp [rpred]; omega
      have h := vsa.sorted rpred ri hlt
      have h1 := vsa.sa_rank ⟨i, by omega⟩
      change vsa.SA ri = ⟨i, by omega⟩ at h1
      rw [h1] at h
      exact h
    have hlex_next : lexLt (suffix s (j.val + 1)) (suffix s (i + 1)) := by
      rw [suffix_succ, suffix_succ]
      exact lexLt_drop_one_of_lcp_pos hlex_ji (by omega)
    let j' : Fin s.length := ⟨j.val + 1, hj1⟩
    let i' : Fin s.length := ⟨i + 1, hi1⟩
    have hrank_lt : (vsa.Rank j').val < (vsa.Rank i').val :=
      rank_lt_of_lexLt vsa hlex_next
    have hdrop : lcp (suffix s j.val) (suffix s i) - 1 ≤
        lcp (suffix s j'.val) (suffix s i'.val) := by
      have := lcp_sub_one_le_lcp_drop_one (suffix s j.val) (suffix s i)
      simpa [j', i', suffix_succ] using this
    have hrange := (lcp_range_min_iff vsa (vsa.Rank j') (vsa.Rank i') hrank_lt).1
      ((vsa.Rank i').val - 1) (by omega) (by omega)
    rw [vsa.sa_rank j', vsa.sa_rank i'] at hrange
    exact Nat.le_trans hdrop hrange

/-- The LCP value computed by Kasai's algorithm at text position `i`:
`lcpAt (Rank i - 1)` when `Rank i > 0`, and `0` when `Rank i = 0`. -/
def kasaiLcp {s : List Nat} (vsa : ValidSuffixArray s) (i : Nat) : Nat :=
  if h : i < s.length then
    let r := (vsa.Rank ⟨i, h⟩).val
    if r > 0 then lcpAt vsa (r - 1) else 0
  else
    0

theorem kasaiLcp_step {s : List Nat} (vsa : ValidSuffixArray s)
    (i : Nat) (hi1 : i + 1 < s.length) :
    kasaiLcp vsa i - 1 ≤ kasaiLcp vsa (i + 1) := by
  have hi : i < s.length := by omega
  simp only [kasaiLcp, hi, hi1, ↓reduceDIte]
  by_cases hri : (vsa.Rank ⟨i, hi⟩).val > 0
  · simp only [hri, ↓reduceIte]
    by_cases hri1 : (vsa.Rank ⟨i + 1, hi1⟩).val > 0
    · simp only [hri1, ↓reduceIte]
      exact kasai_lcp_step_bound vsa i hi1 hri
    · simp only [hri1, ↓reduceIte]
      -- If Rank (i + 1) = 0, then lcpAt (Rank i - 1) ≤ 1 (otherwise Rank j' < Rank (i + 1) = 0)
      by_cases hsmall : lcpAt vsa ((vsa.Rank ⟨i, hi⟩).val - 1) ≤ 1
      · omega
      · exfalso
        let ri : Fin s.length := vsa.Rank ⟨i, hi⟩
        let rpred : Fin s.length := ⟨ri.val - 1, by omega⟩
        let j : Fin s.length := vsa.SA rpred
        have hrpred_succ : rpred.val + 1 < s.length := by
          have := ri.isLt; simp [rpred]; omega
        have hrpred_eq : (⟨rpred.val + 1, hrpred_succ⟩ : Fin s.length) = ri := by
          apply Fin.ext; simp [rpred]; omega
        have hlcp_i : lcpAt vsa (ri.val - 1) = lcp (suffix s j.val) (suffix s i) := by
          change lcpAt vsa rpred.val = _
          rw [lcpAt_eq vsa rpred.val hrpred_succ, hrpred_eq]
          have h1 := vsa.sa_rank ⟨i, hi⟩
          change vsa.SA ri = ⟨i, hi⟩ at h1
          rw [h1]
        have hge2 : 2 ≤ lcp (suffix s j.val) (suffix s i) := by
          rw [← hlcp_i]
          change 2 ≤ lcpAt vsa ((vsa.Rank ⟨i, hi⟩).val - 1)
          omega
        have hjlen : lcp (suffix s j.val) (suffix s i) ≤ (suffix s j.val).length :=
          lcp_le_left _ _
        rw [suffix_length] at hjlen
        have hj1 : j.val + 1 < s.length := by omega
        have hlex_ji : lexLt (suffix s j.val) (suffix s i) := by
          have h := vsa.sorted rpred ri (by simp [rpred]; omega)
          have h1 := vsa.sa_rank ⟨i, hi⟩
          change vsa.SA ri = ⟨i, hi⟩ at h1
          rw [h1] at h
          exact h
        have hlex_next : lexLt (suffix s (j.val + 1)) (suffix s (i + 1)) := by
          rw [suffix_succ, suffix_succ]
          exact lexLt_drop_one_of_lcp_pos hlex_ji (by omega)
        have hrank_lt := rank_lt_of_lexLt vsa (i := ⟨j.val + 1, hj1⟩) (j := ⟨i + 1, hi1⟩) hlex_next
        omega
  · simp [hri]

theorem kasaiLcp_le_remaining {s : List Nat} (vsa : ValidSuffixArray s)
    (i : Nat) (hi : i < s.length) :
    kasaiLcp vsa i ≤ s.length - i := by
  simp only [kasaiLcp, hi, ↓reduceDIte]
  by_cases hri : (vsa.Rank ⟨i, hi⟩).val > 0
  · simp only [hri, ↓reduceIte]
    let ri : Fin s.length := vsa.Rank ⟨i, hi⟩
    have hrpred_succ : ri.val - 1 + 1 < s.length := by
      have := ri.isLt; omega
    rw [lcpAt_eq vsa (ri.val - 1) hrpred_succ]
    have heq : (⟨ri.val - 1 + 1, hrpred_succ⟩ : Fin s.length) = ri := by
      apply Fin.ext; dsimp only; omega
    rw [heq]
    have h1 := vsa.sa_rank ⟨i, hi⟩
    change vsa.SA ri = ⟨i, hi⟩ at h1
    rw [h1]
    have hle := lcp_le_right (suffix s (vsa.SA ⟨ri.val - 1, by omega⟩).val) (suffix s i)
    rwa [suffix_length] at hle
  · simp [hri]

/-- Number of successful character-match extensions performed by Kasai's algorithm at step `i`. -/
def kasaiExtensions {s : List Nat} (vsa : ValidSuffixArray s) : Nat → Nat
  | 0 => kasaiLcp vsa 0
  | i + 1 => kasaiLcp vsa (i + 1) - (kasaiLcp vsa i - 1)

/-- Cumulative number of successful extensions over steps `0, 1, ..., k - 1`. -/
def totalExtensions {s : List Nat} (vsa : ValidSuffixArray s) : Nat → Nat
  | 0 => 0
  | k + 1 => totalExtensions vsa k + kasaiExtensions vsa k

/-- Cumulative character comparisons (at most 1 mismatch comparison per step plus extensions). -/
def totalComparisons {s : List Nat} (vsa : ValidSuffixArray s) (k : Nat) : Nat :=
  totalExtensions vsa k + k

theorem totalExtensions_le_prefix {s : List Nat} (vsa : ValidSuffixArray s) :
    ∀ k : Nat, k < s.length → totalExtensions vsa (k + 1) ≤ kasaiLcp vsa k + k
  | 0, _ => by
    simp [totalExtensions, kasaiExtensions]
  | k + 1, hk => by
    have hk' : k < s.length := by omega
    have ih := totalExtensions_le_prefix vsa k hk'
    have hstep := kasaiLcp_step vsa k hk
    simp only [totalExtensions, kasaiExtensions] at ih ⊢
    omega

/-- **Theorem 3 (Kasai's Linear-Time $2n$ Comparison Bound):**
Across all `n = s.length` steps of Kasai's algorithm, the total number of successful
character extensions is at most `n`, and the total number of character comparisons
(extensions plus at most one terminating mismatch per step) is at most `2 * n`. -/
theorem kasai_linear_comparisons {s : List Nat} (vsa : ValidSuffixArray s) :
    totalExtensions vsa s.length ≤ s.length ∧ totalComparisons vsa s.length ≤ 2 * s.length := by
  cases hlen : s.length with
  | zero =>
    simp [totalExtensions, totalComparisons]
  | succ m =>
    have hm : m < s.length := by omega
    have h1 := totalExtensions_le_prefix vsa m hm
    have h2 := kasaiLcp_le_remaining vsa m hm
    have hext : totalExtensions vsa (m + 1) ≤ m + 1 := by omega
    refine ⟨hext, ?_⟩
    simp only [totalComparisons]
    omega

end Algorithms.KasaiLCP

#print axioms Algorithms.KasaiLCP.lcp_eq_min_of_lexLt
#print axioms Algorithms.KasaiLCP.lcp_range_min_iff
#print axioms Algorithms.KasaiLCP.kasai_lcp_step_bound
#print axioms Algorithms.KasaiLCP.kasaiLcp_step
#print axioms Algorithms.KasaiLCP.kasai_linear_comparisons
