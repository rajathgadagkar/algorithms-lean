namespace Algorithms.ZAlgorithm

/-- Two positions `i` and `j` in `s` both lie in bounds and hold the same character. -/
def CharMatch (s : List α) (i j : Nat) : Prop :=
  ∃ a, s[i]? = some a ∧ s[j]? = some a

/-- Fuel-bounded longest common prefix length starting at `i` and `j`. -/
def lcpAux [DecidableEq α] (s : List α) (i j : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    match s[i]?, s[j]? with
    | some a, some b => if a = b then 1 + lcpAux s (i + 1) (j + 1) fuel else 0
    | _, _ => 0

/-- Longest common prefix of the suffixes `s[i..]` and `s[j..]`. -/
def lcp [DecidableEq α] (s : List α) (i j : Nat) : Nat :=
  lcpAux s i j s.length

/-- The Z-function value at index `i`: length of the longest common prefix of `s` and `s[i..]`. -/
def zVal [DecidableEq α] (s : List α) (i : Nat) : Nat :=
  lcp s 0 i

/-- Z-box invariant for `[L, R]`: `0 < L ≤ R < s.length` and `s[L..R] = s[0..R - L]`. -/
def IsZBox (s : List α) (L R : Nat) : Prop :=
  0 < L ∧ L ≤ R ∧ R < s.length ∧ ∀ d, d ≤ R - L → CharMatch s d (L + d)

/-- Pattern `P` occurs verbatim in text `T` starting at position `pos`. -/
def MatchesAt (P T : List α) (pos : Nat) : Prop :=
  pos + P.length ≤ T.length ∧ ∀ d, d < P.length → P[d]? = T[pos + d]?

/-! ### Fundamental Properties of `lcpAux` and `lcp` -/

theorem lcpAux_le_fuel [DecidableEq α] (s : List α) :
    ∀ fuel i j, lcpAux s i j fuel ≤ fuel
  | 0, _, _ => Nat.le_refl 0
  | fuel + 1, i, j => by
    unfold lcpAux
    cases s[i]? with
    | none => exact Nat.zero_le _
    | some a =>
      cases s[j]? with
      | none => exact Nat.zero_le _
      | some b =>
        dsimp only
        split
        · have := lcpAux_le_fuel s fuel (i + 1) (j + 1); omega
        · exact Nat.zero_le _

theorem lcpAux_charMatch [DecidableEq α] (s : List α) :
    ∀ fuel i j d, d < lcpAux s i j fuel → CharMatch s (i + d) (j + d)
  | 0, _, _, _, hd => by simp [lcpAux] at hd
  | fuel + 1, i, j, d, hd => by
    unfold lcpAux at hd
    cases hi : s[i]? with
    | none => simp [hi] at hd
    | some a =>
      cases hj : s[j]? with
      | none => simp [hi, hj] at hd
      | some b =>
        simp only [hi, hj] at hd
        split at hd
        · rename_i hab
          subst hab
          cases d with
          | zero => exact ⟨a, hi, hj⟩
          | succ d' =>
            have hlt : d' < lcpAux s (i + 1) (j + 1) fuel := by omega
            have hrec := lcpAux_charMatch s fuel (i + 1) (j + 1) d' hlt
            have h1 : i + 1 + d' = i + (d' + 1) := by omega
            have h2 : j + 1 + d' = j + (d' + 1) := by omega
            rw [h1, h2] at hrec
            exact hrec
        · simp at hd

theorem lcpAux_not_charMatch [DecidableEq α] (s : List α) :
    ∀ fuel i j, s.length - i ≤ fuel →
      ¬ CharMatch s (i + lcpAux s i j fuel) (j + lcpAux s i j fuel)
  | 0, i, j, hfuel => by
    simp only [lcpAux, Nat.add_zero]
    intro ⟨a, ha, _⟩
    have hlt : i < s.length := by
      by_cases h : i < s.length
      · exact h
      · have hnone : s[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
        rw [hnone] at ha
        contradiction
    omega
  | fuel + 1, i, j, hfuel => by
    unfold lcpAux
    cases hi : s[i]? with
    | none =>
      simp only [Nat.add_zero]
      intro ⟨a, ha, _⟩
      rw [hi] at ha
      contradiction
    | some a =>
      cases hj : s[j]? with
      | none =>
        simp only [Nat.add_zero]
        intro ⟨b, _, hb⟩
        rw [hj] at hb
        contradiction
      | some b =>
        dsimp only
        split
        · rename_i hab
          have hi_lt : i < s.length := by
            by_cases h : i < s.length
            · exact h
            · have hnone : s[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
              rw [hnone] at hi
              contradiction
          have hrec := lcpAux_not_charMatch s fuel (i + 1) (j + 1) (by omega)
          have h1 : i + (1 + lcpAux s (i + 1) (j + 1) fuel) =
              (i + 1) + lcpAux s (i + 1) (j + 1) fuel := by omega
          have h2 : j + (1 + lcpAux s (i + 1) (j + 1) fuel) =
              (j + 1) + lcpAux s (i + 1) (j + 1) fuel := by omega
          rw [h1, h2]
          exact hrec
        · rename_i hne
          simp only [Nat.add_zero]
          intro ⟨c, hc1, hc2⟩
          rw [hi] at hc1
          rw [hj] at hc2
          have hca : a = c := Option.some.inj hc1
          have hcb : b = c := Option.some.inj hc2
          exact hne (hca.trans hcb.symm)

theorem lcp_charMatch [DecidableEq α] (s : List α) (i j d : Nat)
    (hd : d < lcp s i j) : CharMatch s (i + d) (j + d) :=
  lcpAux_charMatch s s.length i j d hd

theorem lcp_not_charMatch [DecidableEq α] (s : List α) (i j : Nat) :
    ¬ CharMatch s (i + lcp s i j) (j + lcp s i j) :=
  lcpAux_not_charMatch s s.length i j (Nat.sub_le s.length i)

theorem le_lcp [DecidableEq α] (s : List α) (i j k : Nat)
    (h : ∀ d, d < k → CharMatch s (i + d) (j + d)) : k ≤ lcp s i j := by
  by_cases hle : k ≤ lcp s i j
  · exact hle
  · exfalso
    have hlt : lcp s i j < k := by omega
    exact lcp_not_charMatch s i j (h (lcp s i j) hlt)

theorem lcp_le [DecidableEq α] (s : List α) (i j k : Nat)
    (h : ¬ CharMatch s (i + k) (j + k)) : lcp s i j ≤ k := by
  by_cases hle : lcp s i j ≤ k
  · exact hle
  · exfalso
    have hlt : k < lcp s i j := by omega
    exact h (lcp_charMatch s i j k hlt)

theorem lcp_eq [DecidableEq α] (s : List α) (i j k : Nat)
    (hmatch : ∀ d, d < k → CharMatch s (i + d) (j + d))
    (hstop : ¬ CharMatch s (i + k) (j + k)) :
    lcp s i j = k :=
  Nat.le_antisymm (lcp_le s i j k hstop) (le_lcp s i j k hmatch)

/-! ### Part 1: Z-Box Lower Bound & Interior Equality -/

/-- **Z-Box Lower Bound**:
    For any Z-box `[L, R]` and any position `i` with `L < i ≤ R`,
    `zVal s i ≥ min (zVal s (i - L)) (R - i + 1)`. -/
theorem zBox_lower_bound [DecidableEq α] (s : List α) (L R i : Nat)
    (hbox : IsZBox s L R) (hLi : L < i) (hiR : i ≤ R) :
    Nat.min (zVal s (i - L)) (R - i + 1) ≤ zVal s i := by
  change Nat.min (zVal s (i - L)) (R - i + 1) ≤ lcp s 0 i
  apply le_lcp
  intro d hd
  simp only [Nat.zero_add]
  have hd1 : d < zVal s (i - L) := by
    simp only [Nat.min_def] at hd
    split at hd <;> omega
  have hd2 : d < R - i + 1 := by
    simp only [Nat.min_def] at hd
    split at hd <;> omega
  have hcm1 : CharMatch s d ((i - L) + d) := by
    have := lcp_charMatch s 0 (i - L) d hd1
    simpa only [Nat.zero_add] using this
  have hcm2 : CharMatch s ((i - L) + d) (L + ((i - L) + d)) :=
    hbox.2.2.2 ((i - L) + d) (by omega)
  have hidx : L + ((i - L) + d) = i + d := by omega
  rw [hidx] at hcm2
  rcases hcm1 with ⟨a, ha1, ha2⟩
  rcases hcm2 with ⟨b, hb1, hb2⟩
  rw [ha2] at hb1
  have hab : a = b := Option.some.inj hb1
  subst hab
  exact ⟨a, ha1, hb2⟩

/-- **Z-Box Interior Equality (Zero Comparisons Case)**:
    For any Z-box `[L, R]` and `L < i ≤ R`, if `zVal s (i - L) < R - i + 1`,
    then `zVal s i = zVal s (i - L)` exactly. -/
theorem zBox_interior_eq [DecidableEq α] (s : List α) (L R i : Nat)
    (hbox : IsZBox s L R) (hLi : L < i) (hiR : i ≤ R)
    (hlt : zVal s (i - L) < R - i + 1) :
    zVal s i = zVal s (i - L) := by
  have hlo : zVal s (i - L) ≤ zVal s i := by
    have hmin := zBox_lower_bound s L R i hbox hLi hiR
    simp only [Nat.min_def] at hmin
    split at hmin <;> omega
  have hhi : zVal s i ≤ zVal s (i - L) := by
    change lcp s 0 i ≤ zVal s (i - L)
    apply lcp_le
    simp only [Nat.zero_add]
    intro hcm
    let z := zVal s (i - L)
    have hbox_cm : CharMatch s ((i - L) + z) (L + ((i - L) + z)) :=
      hbox.2.2.2 ((i - L) + z) (by omega)
    have hidx : L + ((i - L) + z) = i + z := by omega
    rw [hidx] at hbox_cm
    rcases hcm with ⟨a, ha1, ha2⟩
    rcases hbox_cm with ⟨b, hb1, hb2⟩
    change s[z]? = some a at ha1
    change s[i + z]? = some a at ha2
    rw [ha2] at hb2
    have hab : a = b := Option.some.inj hb2
    subst hab
    have hcontra : CharMatch s (0 + z) ((i - L) + z) := by
      simp only [Nat.zero_add]
      exact ⟨a, ha1, hb1⟩
    exact lcp_not_charMatch s 0 (i - L) hcontra
  exact Nat.le_antisymm hhi hlo

/-! ### Part 2: Exact String Matching via the Z-Array -/

theorem getElem?_append_left_lt (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left hi]

theorem getElem?_append_right_ge (xs ys : List α) (i : Nat) (hi : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  rw [List.getElem?_append_right hi]

theorem mem_of_getElem?_eq_some {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      exact List.Mem.head xs
    | succ i' =>
      simp at h
      exact List.Mem.tail x (ih h)

/-- **Exact String Matching via Z-Array**:
    On `S = P ++ [sep] ++ T` where `sep ∉ P` and `sep ∉ T`, for any valid text offset
    `pos ≤ T.length`, `zVal S (P.length + 1 + pos) = P.length ↔ MatchesAt P T pos`. -/
theorem zVal_pattern_match_iff [DecidableEq α] (P T : List α) (sep : α) (pos : Nat)
    (hsepT : sep ∉ T) (hpos : pos ≤ T.length) :
    zVal (P ++ [sep] ++ T) (P.length + 1 + pos) = P.length ↔ MatchesAt P T pos := by
  let S := P ++ ([sep] ++ T)
  have hS_eq : P ++ [sep] ++ T = S := by simp [S, List.append_assoc]
  rw [hS_eq]
  have hS_left : ∀ d, d < P.length → S[d]? = P[d]? := by
    intro d hd
    exact getElem?_append_left_lt P ([sep] ++ T) d hd
  have hS_sep : S[P.length]? = some sep := by
    rw [getElem?_append_right_ge P ([sep] ++ T) P.length (Nat.le_refl _)]
    simp
  have hS_right : ∀ k, S[P.length + 1 + k]? = T[k]? := by
    intro k
    rw [getElem?_append_right_ge P ([sep] ++ T) (P.length + 1 + k) (by omega)]
    have hsub : P.length + 1 + k - P.length = k + 1 := by omega
    rw [hsub]
    rfl
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · cases hP : P.length with
      | zero => omega
      | succ m =>
        have hlt : m < zVal S (P.length + 1 + pos) := by omega
        have hcm := lcp_charMatch S 0 (P.length + 1 + pos) m hlt
        rcases hcm with ⟨a, _, ha2⟩
        have hidx : P.length + 1 + pos + m = P.length + 1 + (pos + m) := by omega
        rw [hidx, hS_right] at ha2
        by_cases hbound : pos + m < T.length
        · omega
        · have hnone : T[pos + m]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hbound)
          rw [hnone] at ha2
          contradiction
    · intro d hd
      have hlt : d < zVal S (P.length + 1 + pos) := by omega
      have hcm := lcp_charMatch S 0 (P.length + 1 + pos) d hlt
      simp only [Nat.zero_add] at hcm
      rcases hcm with ⟨a, ha1, ha2⟩
      have hidx : P.length + 1 + pos + d = P.length + 1 + (pos + d) := by omega
      rw [hS_left d hd] at ha1
      rw [hidx, hS_right] at ha2
      rw [ha1, ha2]
  · intro ⟨hbound, hmatch⟩
    unfold zVal
    apply lcp_eq
    · intro d hd
      simp only [Nat.zero_add]
      unfold CharMatch
      have hidx : P.length + 1 + pos + d = P.length + 1 + (pos + d) := by omega
      rw [hS_left d hd, hidx, hS_right]
      have hPe : P[d]? = some P[d] := List.getElem?_eq_getElem hd
      exact ⟨P[d], hPe, (hmatch d hd).symm.trans hPe⟩
    · simp only [Nat.zero_add]
      intro ⟨a, ha1, ha2⟩
      rw [hS_sep] at ha1
      have hasep : sep = a := Option.some.inj ha1
      subst hasep
      have hidx : P.length + 1 + pos + P.length = P.length + 1 + (pos + P.length) := by omega
      rw [hidx, hS_right] at ha2
      exact hsepT (mem_of_getElem?_eq_some ha2)

/-- Corollary for non-empty patterns: no separate `pos ≤ T.length` assumption is needed. -/
theorem zVal_pattern_match_iff_nonempty [DecidableEq α] (P T : List α) (sep : α) (pos : Nat)
    (hP : 0 < P.length) (hsepT : sep ∉ T) :
    zVal (P ++ [sep] ++ T) (P.length + 1 + pos) = P.length ↔ MatchesAt P T pos := by
  by_cases hpos : pos ≤ T.length
  · exact zVal_pattern_match_iff P T sep pos hsepT hpos
  · constructor
    · intro hz
      exfalso
      have hlt : 0 < zVal (P ++ [sep] ++ T) (P.length + 1 + pos) := by omega
      have hcm := lcp_charMatch (P ++ [sep] ++ T) 0 (P.length + 1 + pos) 0 hlt
      rcases hcm with ⟨a, _, ha2⟩
      have hS_eq : P ++ [sep] ++ T = P ++ ([sep] ++ T) := by simp [List.append_assoc]
      rw [hS_eq, Nat.add_zero] at ha2
      rw [getElem?_append_right_ge P ([sep] ++ T) (P.length + 1 + pos) (by omega)] at ha2
      have hsub : P.length + 1 + pos - P.length = pos + 1 := by omega
      rw [hsub] at ha2
      change T[pos]? = some a at ha2
      have hnone : T[pos]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at ha2
      contradiction
    · intro ⟨hbound, _⟩
      omega

end Algorithms.ZAlgorithm

#print axioms Algorithms.ZAlgorithm.zBox_lower_bound
#print axioms Algorithms.ZAlgorithm.zBox_interior_eq
#print axioms Algorithms.ZAlgorithm.zVal_pattern_match_iff
#print axioms Algorithms.ZAlgorithm.zVal_pattern_match_iff_nonempty
