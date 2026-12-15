namespace Algorithms.Manacher

/-- Two indices `i` and `j` are in-bounds in `s` and hold the same character. -/
def CharMatch {α : Type} (s : List α) (i j : Nat) : Prop :=
  ∃ a, s[i]? = some a ∧ s[j]? = some a

theorem charMatch_symm {α : Type} {s : List α} {i j : Nat}
    (h : CharMatch s i j) : CharMatch s j i := by
  rcases h with ⟨a, hi, hj⟩
  exact ⟨a, hj, hi⟩

theorem charMatch_trans {α : Type} {s : List α} {i j k : Nat}
    (h1 : CharMatch s i j) (h2 : CharMatch s j k) : CharMatch s i k := by
  rcases h1 with ⟨a, hi, hj1⟩
  rcases h2 with ⟨b, hj2, hk⟩
  rw [hj1] at hj2
  cases hj2
  exact ⟨a, hi, hk⟩

theorem charMatch_self_of_lt {α : Type} {s : List α} {i : Nat} (hi : i < s.length) :
    CharMatch s i i :=
  ⟨s[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi⟩

theorem lt_length_of_charMatch_right {α : Type} {s : List α} {i j : Nat}
    (h : CharMatch s i j) : j < s.length := by
  rcases h with ⟨a, _, hj⟩
  by_cases hlt : j < s.length
  · exact hlt
  · have hnone : s[j]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hj
    cases hj

/-- `IsPalRad s c r` means `s` has a palindrome of radius `r` centered at `c`
(with `r ≤ c` so `c - d` never underflows, and `s[c - d] = s[c + d]` in-bounds for all `d ≤ r`). -/
def IsPalRad {α : Type} (s : List α) (c r : Nat) : Prop :=
  r ≤ c ∧ ∀ d ≤ r, CharMatch s (c - d) (c + d)

/-- `IsPalBox s C R` means `(C, R)` is a valid palindrome box centered at `C`
extending to right endpoint `R` (so radius is `R - C`). -/
def IsPalBox {α : Type} (s : List α) (C R : Nat) : Prop :=
  C ≤ R ∧ IsPalRad s C (R - C)

theorem isPalRad_mono {α : Type} {s : List α} {c r₁ r₂ : Nat}
    (h : IsPalRad s c r₂) (hle : r₁ ≤ r₂) : IsPalRad s c r₁ :=
  ⟨Nat.le_trans hle h.1, fun d hd => h.2 d (Nat.le_trans hd hle)⟩

theorem isPalRad_zero {α : Type} {s : List α} {c : Nat} (hc : c < s.length) :
    IsPalRad s c 0 := by
  refine ⟨Nat.zero_le c, fun d hd => ?_⟩
  have hd0 : d = 0 := by omega
  subst hd0
  simpa using charMatch_self_of_lt hc

theorem isPalRad_succ {α : Type} {s : List α} {c r : Nat}
    (h : IsPalRad s c r) (hle : r + 1 ≤ c) (hm : CharMatch s (c - (r + 1)) (c + (r + 1))) :
    IsPalRad s c (r + 1) := by
  refine ⟨hle, fun d hd => ?_⟩
  by_cases hlt : d ≤ r
  · exact h.2 d hlt
  · have heq : d = r + 1 := by omega
    subst heq
    exact hm

/-- Fuel-bounded helper computing the maximal palindrome radius around `c` starting from `d`. -/
def palRadAux {α : Type} [DecidableEq α] (s : List α) (c d : Nat) : Nat → Nat
  | 0 => d
  | fuel + 1 =>
    if d + 1 ≤ c then
      match s[c - (d + 1)]?, s[c + (d + 1)]? with
      | some a, some b => if a = b then palRadAux s c (d + 1) fuel else d
      | _, _ => d
    else d

/-- The maximal palindrome radius of `s` centered at index `c`. -/
def palRad {α : Type} [DecidableEq α] (s : List α) (c : Nat) : Nat :=
  palRadAux s c 0 c

theorem palRadAux_isPalRad {α : Type} [DecidableEq α] (s : List α) (c : Nat) :
    ∀ (fuel d : Nat), IsPalRad s c d → IsPalRad s c (palRadAux s c d fuel)
  | 0, d, hd => hd
  | fuel + 1, d, hd => by
    unfold palRadAux
    by_cases hle : d + 1 ≤ c
    · simp only [hle, ↓reduceIte]
      cases hl : s[c - (d + 1)]? with
      | none => exact hd
      | some a =>
        cases hr : s[c + (d + 1)]? with
        | none => exact hd
        | some b =>
          dsimp only
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            subst hab
            exact palRadAux_isPalRad s c fuel (d + 1) (isPalRad_succ hd hle ⟨a, hl, hr⟩)
          · simp only [hab, ↓reduceIte]
            exact hd
    · simp only [hle, ↓reduceIte]
      exact hd

theorem palRadAux_max {α : Type} [DecidableEq α] (s : List α) (c : Nat) :
    ∀ (fuel d : Nat), c ≤ d + fuel → ¬ IsPalRad s c (palRadAux s c d fuel + 1)
  | 0, d, hfuel => by
    unfold palRadAux
    intro hpal
    have := hpal.1
    omega
  | fuel + 1, d, hfuel => by
    unfold palRadAux
    by_cases hle : d + 1 ≤ c
    · simp only [hle, ↓reduceIte]
      cases hl : s[c - (d + 1)]? with
      | none =>
        intro hpal
        rcases hpal.2 (d + 1) (Nat.le_refl _) with ⟨a, ha, _⟩
        rw [hl] at ha
        cases ha
      | some a =>
        cases hr : s[c + (d + 1)]? with
        | none =>
          intro hpal
          rcases hpal.2 (d + 1) (Nat.le_refl _) with ⟨b, _, hb⟩
          rw [hr] at hb
          cases hb
        | some b =>
          dsimp only
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            exact palRadAux_max s c fuel (d + 1) (by omega)
          · simp only [hab, ↓reduceIte]
            intro hpal
            rcases hpal.2 (d + 1) (Nat.le_refl _) with ⟨x, hx1, hx2⟩
            rw [hl] at hx1
            rw [hr] at hx2
            cases hx1
            cases hx2
            exact hab rfl
    · simp only [hle, ↓reduceIte]
      intro hpal
      exact hle hpal.1

theorem palRad_isPalRad {α : Type} [DecidableEq α] (s : List α) {c : Nat} (hc : c < s.length) :
    IsPalRad s c (palRad s c) :=
  palRadAux_isPalRad s c c 0 (isPalRad_zero hc)

theorem palRad_max {α : Type} [DecidableEq α] (s : List α) (c : Nat) :
    ¬ IsPalRad s c (palRad s c + 1) :=
  palRadAux_max s c c 0 (by omega)

theorem le_palRad {α : Type} [DecidableEq α] (s : List α) {c r : Nat}
    (h : IsPalRad s c r) : r ≤ palRad s c := by
  by_cases hle : r ≤ palRad s c
  · exact hle
  · exfalso
    exact palRad_max s c (isPalRad_mono h (by omega))

theorem palRad_le {α : Type} [DecidableEq α] (s : List α) {c r : Nat}
    (hc : c < s.length) (hnot : ¬ IsPalRad s c (r + 1)) : palRad s c ≤ r := by
  by_cases hle : palRad s c ≤ r
  · exact hle
  · exfalso
    exact hnot (isPalRad_mono (palRad_isPalRad s hc) (by omega))

/-- Inside a palindrome box `(C, R)`, any index `k` with `2 * C - R ≤ k ≤ R`
matches its mirror `2 * C - k` across `C`. -/
theorem palBox_mirror_point {α : Type} {s : List α} {C R k : Nat}
    (hbox : IsPalBox s C R) (hlo : 2 * C - R ≤ k) (hhi : k ≤ R) :
    CharMatch s k (2 * C - k) := by
  have hCR : C ≤ R := hbox.1
  have hrad : R - C ≤ C := hbox.2.1
  by_cases hle : C ≤ k
  · have hd : k - C ≤ R - C := by omega
    have hm := hbox.2.2 (k - C) hd
    have h1 : C - (k - C) = 2 * C - k := by omega
    have h2 : C + (k - C) = k := by omega
    rw [h1, h2] at hm
    exact charMatch_symm hm
  · have hd : C - k ≤ R - C := by omega
    have hm := hbox.2.2 (C - k) hd
    have h1 : C - (C - k) = k := by omega
    have h2 : C + (C - k) = 2 * C - k := by omega
    rw [h1, h2] at hm
    exact hm

/-- **Box Mirror Equivalence:** Inside palindrome box `(C, R)`, for `C < i ≤ R` with
mirror `i' = 2 * C - i` and any offset `d ≤ R - i`, characters at `i ± d` match
if and only if characters at `i' ± d` match. -/
theorem palBox_mirror_charMatch_iff {α : Type} {s : List α} {C R i d : Nat}
    (hbox : IsPalBox s C R) (hCi : C < i) (hiR : i ≤ R) (hd : d ≤ R - i) :
    CharMatch s (i - d) (i + d) ↔ CharMatch s ((2 * C - i) - d) ((2 * C - i) + d) := by
  have hCR : C ≤ R := hbox.1
  have hrad : R - C ≤ C := hbox.2.1
  have hm1 : CharMatch s (i + d) ((2 * C - i) - d) := by
    have h := palBox_mirror_point hbox (k := i + d) (by omega) (by omega)
    have heq : 2 * C - (i + d) = (2 * C - i) - d := by omega
    rw [heq] at h
    exact h
  have hm2 : CharMatch s (i - d) ((2 * C - i) + d) := by
    have h := palBox_mirror_point hbox (k := i - d) (by omega) (by omega)
    have heq : 2 * C - (i - d) = (2 * C - i) + d := by omega
    rw [heq] at h
    exact h
  constructor
  · intro h
    exact charMatch_trans (charMatch_symm hm1) (charMatch_trans (charMatch_symm h) hm2)
  · intro h
    exact charMatch_trans hm2 (charMatch_trans (charMatch_symm h) (charMatch_symm hm1))

/-- **Theorem 1 (Manacher Mirror Symmetry):** Inside palindrome box `(C, R)`,
for `C < i ≤ R` with mirror `i' = 2 * C - i`, the palindrome radius at `i` is
at least `min (palRad s i') (R - i)`. -/
theorem mirror_lower_bound {α : Type} [DecidableEq α] (s : List α) {C R i : Nat}
    (hbox : IsPalBox s C R) (hCi : C < i) (hiR : i ≤ R) :
    min (palRad s (2 * C - i)) (R - i) ≤ palRad s i := by
  have hCR : C ≤ R := hbox.1
  have hrad : R - C ≤ C := hbox.2.1
  have hRlt : R < s.length := by
    have hm := hbox.2.2 (R - C) (Nat.le_refl _)
    have heq : C + (R - C) = R := by omega
    rw [heq] at hm
    exact lt_length_of_charMatch_right hm
  have hi'lt : 2 * C - i < s.length := by omega
  have hpal' : IsPalRad s (2 * C - i) (palRad s (2 * C - i)) := palRad_isPalRad s hi'lt
  apply le_palRad s
  refine ⟨by omega, fun d hd => ?_⟩
  have hd1 : d ≤ palRad s (2 * C - i) := by omega
  have hd2 : d ≤ R - i := by omega
  exact (palBox_mirror_charMatch_iff hbox hCi hiR hd2).mpr (hpal'.2 d hd1)

/-- **Theorem 2 (Manacher Interior Exact Equality):** If the mirrored palindrome
lies strictly inside the box (`palRad s i' < R - i`), then `palRad s i = palRad s i'`,
so Manacher's algorithm needs zero character comparisons at index `i`. -/
theorem mirror_interior_eq {α : Type} [DecidableEq α] (s : List α) {C R i : Nat}
    (hbox : IsPalBox s C R) (hCi : C < i) (hiR : i ≤ R)
    (hstrict : palRad s (2 * C - i) < R - i) :
    palRad s i = palRad s (2 * C - i) := by
  have hCR : C ≤ R := hbox.1
  have hrad : R - C ≤ C := hbox.2.1
  have hRlt : R < s.length := by
    have hm := hbox.2.2 (R - C) (Nat.le_refl _)
    have heq : C + (R - C) = R := by omega
    rw [heq] at hm
    exact lt_length_of_charMatch_right hm
  have hilt : i < s.length := by omega
  have hi'lt : 2 * C - i < s.length := by omega
  have hlo : palRad s (2 * C - i) ≤ palRad s i := by
    have h := mirror_lower_bound s hbox hCi hiR
    omega
  have hhi : palRad s i ≤ palRad s (2 * C - i) := by
    apply palRad_le s hilt
    intro hpal
    have hmatch_i : CharMatch s (i - (palRad s (2 * C - i) + 1)) (i + (palRad s (2 * C - i) + 1)) :=
      hpal.2 (palRad s (2 * C - i) + 1) (Nat.le_refl _)
    have hmatch_i' :
        CharMatch s ((2 * C - i) - (palRad s (2 * C - i) + 1))
          ((2 * C - i) + (palRad s (2 * C - i) + 1)) :=
      (palBox_mirror_charMatch_iff hbox hCi hiR (by omega)).mp hmatch_i
    have hpal' : IsPalRad s (2 * C - i) (palRad s (2 * C - i) + 1) :=
      isPalRad_succ (palRad_isPalRad s hi'lt) (by omega) hmatch_i'
    exact palRad_max s (2 * C - i) hpal'
  omega

end Algorithms.Manacher

#print axioms Algorithms.Manacher.palBox_mirror_charMatch_iff
#print axioms Algorithms.Manacher.mirror_lower_bound
#print axioms Algorithms.Manacher.mirror_interior_eq
