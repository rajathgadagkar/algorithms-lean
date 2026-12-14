/-
  Theorem 22: Knuth–Morris–Pratt (KMP) Prefix Function & Failure-Link Soundness
  (Knuth–Morris–Pratt 1977)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.KmpPrefixFunction

/-- `IsBorder P len hlen b` states that `b` is the length of a proper border of the prefix
    `P[0 .. len - 1]`: i.e., `b < len` and `P[0 .. b - 1] = P[len - b .. len - 1]`. -/
structure IsBorder {α : Type} {m : Nat} (P : Fin m → α) (len : Nat) (hlen : len ≤ m) (b : Nat) : Prop where
  lt : b < len
  eq : ∀ i : Nat, (hi : i < b) → P ⟨i, by omega⟩ = P ⟨len - b + i, by omega⟩

/-- Strictly decreasing list of natural numbers. -/
def StrictlyDecreasing : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ StrictlyDecreasing (b :: rest)

/-! ### Fundamental Structural Lemmas on Borders -/

/-- `0` is a proper border of every non-empty prefix `P[0 .. len - 1]`. -/
theorem isBorder_zero {α : Type} {m : Nat} (P : Fin m → α) {len : Nat}
    (hlen : len ≤ m) (h1 : 1 ≤ len) :
    IsBorder P len hlen 0 :=
  ⟨by omega, fun _ hi => by omega⟩

/-- Transitivity of borders: a proper border of a proper border is a proper border. -/
theorem isBorder_trans {α : Type} {m : Nat} {P : Fin m → α} {len b₁ b₂ : Nat}
    {hlen : len ≤ m} (h1 : IsBorder P len hlen b₁)
    (h2 : IsBorder P b₁ (by have := h1.lt; omega) b₂) :
    IsBorder P len hlen b₂ := by
  refine ⟨by have := h1.lt; have := h2.lt; omega, ?_⟩
  intro i hi
  have eq1 := h2.eq i hi
  have hlt1 : b₁ - b₂ + i < b₁ := by have := h2.lt; omega
  have eq2 := h1.eq (b₁ - b₂ + i) hlt1
  have hidx : len - b₁ + (b₁ - b₂ + i) = len - b₂ + i := by
    have := h1.lt; have := h2.lt; omega
  rw [eq1, eq2]
  congr 1
  exact Fin.ext hidx

/-- Any shorter border `b₂ < b₁` of `P[0 .. len - 1]` is also a proper border of `P[0 .. b₁ - 1]`. -/
theorem isBorder_of_lt {α : Type} {m : Nat} {P : Fin m → α} {len b₁ b₂ : Nat}
    {hlen : len ≤ m} (h1 : IsBorder P len hlen b₁) (h2 : IsBorder P len hlen b₂)
    (hlt : b₂ < b₁) :
    IsBorder P b₁ (by have := h1.lt; omega) b₂ := by
  refine ⟨hlt, ?_⟩
  intro i hi
  have eq2 := h2.eq i hi
  have hlt1 : b₁ - b₂ + i < b₁ := by omega
  have eq1 := h1.eq (b₁ - b₂ + i) hlt1
  have hidx : len - b₁ + (b₁ - b₂ + i) = len - b₂ + i := by
    have := h1.lt; omega
  rw [eq2, eq1]
  congr 1
  exact Fin.ext hidx.symm

/-- Border extension (forward): if `b + 1` is a border of `P[0 .. len]`,
    then `b` is a border of `P[0 .. len - 1]` and `P[b] = P[len]`. -/
theorem isBorder_succ_elim {α : Type} {m : Nat} {P : Fin m → α} {len b : Nat}
    {hlen : len + 1 ≤ m} (h : IsBorder P (len + 1) hlen (b + 1)) :
    IsBorder P len (by omega) b ∧
    P ⟨b, by have := h.lt; omega⟩ = P ⟨len, by omega⟩ := by
  have hbl : b < len := by have := h.lt; omega
  constructor
  · refine ⟨hbl, ?_⟩
    intro i hi
    have eq := h.eq i (by omega)
    have hidx : len + 1 - (b + 1) + i = len - b + i := by omega
    rw [eq]
    congr 1
    exact Fin.ext hidx
  · have eq := h.eq b (by omega)
    have hidx : len + 1 - (b + 1) + b = len := by omega
    rw [eq]
    congr 1
    exact Fin.ext hidx

/-- Border extension (backward): if `b` is a border of `P[0 .. len - 1]` and `P[b] = P[len]`,
    then `b + 1` is a border of `P[0 .. len]`. -/
theorem isBorder_succ_intro {α : Type} {m : Nat} {P : Fin m → α} {len b : Nat}
    {hlen : len + 1 ≤ m} (hb : IsBorder P len (by omega) b)
    (heq : P ⟨b, by have := hb.lt; omega⟩ = P ⟨len, by omega⟩) :
    IsBorder P (len + 1) hlen (b + 1) := by
  have hbl : b < len := hb.lt
  refine ⟨by omega, ?_⟩
  intro i hi
  by_cases hilt : i < b
  · have eq := hb.eq i hilt
    have hidx : len - b + i = len + 1 - (b + 1) + i := by omega
    rw [eq]
    congr 1
    exact Fin.ext hidx
  · have hieq : i = b := by omega
    subst hieq
    have hidx : len = len + 1 - (i + 1) + i := by omega
    rw [heq]
    congr 1
    exact Fin.ext hidx

/-! ### KMP Prefix Function (Linear-Time Failure-Link Recurrence) -/

/-- KMP fallback loop: follows failure links `q ↦ pi q` until `P[q] = P[nextIdx]` or `q = 0`. -/
def kmpFallback {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (nextIdx : Nat) (hnext : nextIdx < m)
    (pi : (j : Nat) → j ≤ nextIdx → Nat)
    (hpi_lt : ∀ j (hj : j ≤ nextIdx), 1 ≤ j → pi j hj < j)
    (q : Nat) (hq : q ≤ nextIdx) : Nat :=
  if hq0 : q = 0 then
    if P ⟨0, by omega⟩ = P ⟨nextIdx, hnext⟩ then 1 else 0
  else
    if P ⟨q, by omega⟩ = P ⟨nextIdx, hnext⟩ then
      q + 1
    else
      have : pi q hq < q := hpi_lt q hq (by omega)
      kmpFallback P nextIdx hnext pi hpi_lt (pi q hq) (by omega)
termination_by q

private theorem kmpFallback_le {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (nextIdx : Nat) (hnext : nextIdx < m)
    (pi : (j : Nat) → j ≤ nextIdx → Nat)
    (hpi_lt : ∀ j (hj : j ≤ nextIdx), 1 ≤ j → pi j hj < j)
    (q : Nat) (hq : q ≤ nextIdx) :
    kmpFallback P nextIdx hnext pi hpi_lt q hq ≤ q + 1 := by
  rw [kmpFallback]
  by_cases hq0 : q = 0
  · simp only [hq0, ↓reduceDIte]
    split <;> omega
  · simp only [hq0, ↓reduceDIte]
    split
    · omega
    · have hlt : pi q hq < q := hpi_lt q hq (by omega)
      have ih := kmpFallback_le P nextIdx hnext pi hpi_lt (pi q hq) (by omega)
      omega
termination_by q

/-- Bottom-up KMP prefix table computed by structural recursion on `len`,
    returning for every `j ≤ len` its prefix value together with `1 ≤ j → π(j) < j`. -/
def kmpPiTable {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α) :
    (len : Nat) → len ≤ m → (j : Nat) → j ≤ len → { r : Nat // 1 ≤ j → r < j }
  | 0, _, _, _ => ⟨0, fun h => by omega⟩
  | 1, _, _, _ => ⟨0, fun _ => by omega⟩
  | len + 2, hlen, j, hj =>
    let tbl := kmpPiTable P (len + 1) (by omega)
    if hjle : j ≤ len + 1 then
      tbl j hjle
    else
      let prev := tbl (len + 1) (Nat.le_refl _)
      let pi := fun k (hk : k ≤ len + 1) => (tbl k hk).val
      let hpi_lt := fun k (hk : k ≤ len + 1) (h1 : 1 ≤ k) => (tbl k hk).property h1
      let hprev_le : prev.val ≤ len + 1 := by
        have := prev.property (by omega); omega
      let r := kmpFallback P (len + 1) (by omega) pi hpi_lt prev.val hprev_le
      ⟨r, fun _ => by
        have h1 : r ≤ prev.val + 1 :=
          kmpFallback_le P (len + 1) (by omega) pi hpi_lt prev.val hprev_le
        have h2 : prev.val < len + 1 := prev.property (by omega)
        omega⟩

/-- The KMP prefix (failure) function `π(len)` for the prefix `P[0 .. len - 1]`. -/
def kmpPi {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (len : Nat) (hlen : len ≤ m) : Nat :=
  (kmpPiTable P len hlen len (Nat.le_refl len)).val

theorem kmpPi_lt {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (len : Nat) (hlen : len ≤ m) (h1 : 1 ≤ len) :
    kmpPi P len hlen < len :=
  (kmpPiTable P len hlen len (Nat.le_refl len)).property h1

/-! ### Part 1: Prefix Function Correctness -/

/-- Invariant of the KMP fallback loop: given a valid border `q` of `P[0 .. nextIdx - 1]`
    that upper-bounds all extendable borders, `kmpFallback` returns the exact longest
    proper border of `P[0 .. nextIdx]`. -/
private theorem kmpFallback_spec {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (nextIdx : Nat) (hnext : nextIdx < m) (hpos : 1 ≤ nextIdx)
    (pi : (j : Nat) → j ≤ nextIdx → Nat)
    (hpi_lt : ∀ j (hj : j ≤ nextIdx), 1 ≤ j → pi j hj < j)
    (hpi_spec : ∀ j (hj : j ≤ nextIdx), 1 ≤ j →
      IsBorder P j (by omega) (pi j hj) ∧
      ∀ b, IsBorder P j (by omega) b → b ≤ pi j hj)
    (q : Nat) (hq : q ≤ nextIdx)
    (hq_border : IsBorder P nextIdx (by omega) q)
    (hq_max : ∀ b, (hb : IsBorder P nextIdx (by omega) b) →
      P ⟨b, by have := hb.lt; omega⟩ = P ⟨nextIdx, hnext⟩ → b ≤ q) :
    let r := kmpFallback P nextIdx hnext pi hpi_lt q hq
    IsBorder P (nextIdx + 1) (by omega) r ∧
    ∀ b', IsBorder P (nextIdx + 1) (by omega) b' → b' ≤ r := by
  rw [kmpFallback]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceDIte]
    by_cases heq : P ⟨0, by omega⟩ = P ⟨nextIdx, hnext⟩
    · simp only [heq, ↓reduceIte]
      constructor
      · exact isBorder_succ_intro (isBorder_zero P (by omega) hpos) heq
      · intro b' hb'
        cases b' with
        | zero => omega
        | succ b =>
          have ⟨hb, hpeq⟩ := isBorder_succ_elim hb'
          have hble : b ≤ 0 := hq_max b hb hpeq
          omega
    · simp only [heq, ↓reduceIte]
      constructor
      · exact isBorder_zero P (by omega) (by omega)
      · intro b' hb'
        cases b' with
        | zero => omega
        | succ b =>
          have ⟨hb, hpeq⟩ := isBorder_succ_elim hb'
          have hble : b ≤ 0 := hq_max b hb hpeq
          have hb0 : b = 0 := by omega
          subst hb0
          exact absurd hpeq heq
  · simp only [hq0, ↓reduceDIte]
    by_cases heq : P ⟨q, by omega⟩ = P ⟨nextIdx, hnext⟩
    · simp only [heq, ↓reduceIte]
      constructor
      · exact isBorder_succ_intro hq_border heq
      · intro b' hb'
        cases b' with
        | zero => omega
        | succ b =>
          have ⟨hb, hpeq⟩ := isBorder_succ_elim hb'
          have hble : b ≤ q := hq_max b hb hpeq
          omega
    · simp only [heq, ↓reduceIte]
      have hq1 : 1 ≤ q := by omega
      have hlt : pi q hq < q := hpi_lt q hq hq1
      have ⟨hpi_b, hpi_max⟩ := hpi_spec q hq hq1
      have hq'_border : IsBorder P nextIdx (by omega) (pi q hq) :=
        isBorder_trans hq_border hpi_b
      have hq'_max : ∀ b, (hb : IsBorder P nextIdx (by omega) b) →
          P ⟨b, by have := hb.lt; omega⟩ = P ⟨nextIdx, hnext⟩ → b ≤ pi q hq := by
        intro b hb hpeq
        have hble : b ≤ q := hq_max b hb hpeq
        have hbne : b ≠ q := by
          intro hbq
          subst hbq
          exact heq hpeq
        have hblt : b < q := by omega
        have hbq_border : IsBorder P q (by omega) b := isBorder_of_lt hq_border hb hblt
        exact hpi_max b hbq_border
      exact kmpFallback_spec P nextIdx hnext hpos pi hpi_lt hpi_spec
        (pi q hq) (by omega) hq'_border hq'_max
termination_by q

private theorem kmpPiTable_spec {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α) :
    ∀ (len : Nat) (hlen : len ≤ m) (j : Nat) (hj : j ≤ len), 1 ≤ j →
      IsBorder P j (by omega) (kmpPiTable P len hlen j hj).val ∧
      ∀ b, IsBorder P j (by omega) b → b ≤ (kmpPiTable P len hlen j hj).val := by
  intro len
  induction len with
  | zero =>
    intro _ j hj h1; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro hlen j hj h1
      have hj1 : j = 1 := by omega
      subst hj1
      simp only [kmpPiTable]
      exact ⟨isBorder_zero P (by omega) h1, fun b hb => by have := hb.lt; omega⟩
    | succ k' =>
      intro hlen j hj h1
      simp only [kmpPiTable]
      by_cases hjle : j ≤ k' + 1
      · simp only [hjle, ↓reduceDIte]
        exact ih (by omega) j hjle h1
      · simp only [hjle, ↓reduceDIte]
        have hjeq : j = k' + 2 := by omega
        subst hjeq
        have hprev := ih (by omega) (k' + 1) (Nat.le_refl _) (by omega)
        exact kmpFallback_spec P (k' + 1) (by omega) (by omega)
          (fun t ht => (kmpPiTable P (k' + 1) (by omega) t ht).val)
          (fun t ht ht1 => (kmpPiTable P (k' + 1) (by omega) t ht).property ht1)
          (fun t ht ht1 => ih (by omega) t ht ht1)
          (kmpPiTable P (k' + 1) (by omega) (k' + 1) (Nat.le_refl _)).val
          (by have := (kmpPiTable P (k' + 1) (by omega) (k' + 1) (Nat.le_refl _)).property (by omega); omega)
          hprev.1
          (fun b hb _ => hprev.2 b hb)

/-- **Theorem 1 (KMP Prefix Function Correctness):** For every non-empty prefix
    `P[0 .. len - 1]` (`1 ≤ len ≤ m`), `kmpPi P len hlen` computes the exact length
    of its longest proper border. -/
theorem kmpPi_spec {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (len : Nat) (hlen : len ≤ m) (h1 : 1 ≤ len) :
    IsBorder P len hlen (kmpPi P len hlen) ∧
    ∀ b, IsBorder P len hlen b → b ≤ kmpPi P len hlen :=
  kmpPiTable_spec P len hlen len (Nat.le_refl len) h1

/-! ### Part 2: Border-Chain Completeness -/

/-- Enumerates the failure-link chain starting at `b`: `[b, π(b), π(π(b)), ..., 0]`. -/
def borderChainFrom {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (b : Nat) (hb : b ≤ m) : List Nat :=
  if hb0 : b = 0 then
    [0]
  else
    have : kmpPi P b hb < b := kmpPi_lt P b hb (by omega)
    b :: borderChainFrom P (kmpPi P b hb) (by omega)
termination_by b

/-- The complete failure-link border chain of prefix `P[0 .. len - 1]`. -/
def borderChain {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (len : Nat) (hlen : len ≤ m) (h1 : 1 ≤ len) : List Nat :=
  borderChainFrom P (kmpPi P len hlen) (by have := kmpPi_lt P len hlen h1; omega)

private theorem borderChainFrom_head {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (b : Nat) (hb : b ≤ m) :
    ∃ rest, borderChainFrom P b hb = b :: rest := by
  rw [borderChainFrom]
  by_cases hb0 : b = 0
  · subst hb0; exact ⟨[], by simp⟩
  · simp only [hb0, ↓reduceDIte]; exact ⟨_, rfl⟩

private theorem borderChainFrom_strictlyDecreasing {α : Type} [DecidableEq α] {m : Nat}
    (P : Fin m → α) (b : Nat) (hb : b ≤ m) :
    StrictlyDecreasing (borderChainFrom P b hb) := by
  rw [borderChainFrom]
  by_cases hb0 : b = 0
  · subst hb0; simp [StrictlyDecreasing]
  · simp only [hb0, ↓reduceDIte]
    have hlt : kmpPi P b hb < b := kmpPi_lt P b hb (by omega)
    have ih := borderChainFrom_strictlyDecreasing P (kmpPi P b hb) (by omega)
    rcases borderChainFrom_head P (kmpPi P b hb) (by omega) with ⟨rest, hrest⟩
    rw [hrest] at ih ⊢
    exact ⟨hlt, ih⟩
termination_by b

private theorem borderChainFrom_sound {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    {len : Nat} {hlen : len ≤ m} (q : Nat) (hq : q ≤ m)
    (hq_b : IsBorder P len hlen q) :
    ∀ x ∈ borderChainFrom P q hq, IsBorder P len hlen x := by
  rw [borderChainFrom]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceDIte, List.mem_singleton]
    rintro x rfl
    exact hq_b
  · simp only [hq0, ↓reduceDIte, List.mem_cons]
    have hlt : kmpPi P q hq < q := kmpPi_lt P q hq (by omega)
    have hpi_b : IsBorder P q hq (kmpPi P q hq) := (kmpPi_spec P q hq (by omega)).1
    have hq'_b : IsBorder P len hlen (kmpPi P q hq) := isBorder_trans hq_b hpi_b
    have ih := borderChainFrom_sound P (kmpPi P q hq) (by omega) hq'_b
    intro x hx
    rcases hx with rfl | htl
    · exact hq_b
    · exact ih x htl
termination_by q

private theorem borderChainFrom_complete {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    {len : Nat} {hlen : len ≤ m} (q : Nat) (hq : q ≤ m)
    (hq_b : IsBorder P len hlen q) (b : Nat) (hb : IsBorder P len hlen b) (hble : b ≤ q) :
    b ∈ borderChainFrom P q hq := by
  rw [borderChainFrom]
  by_cases hq0 : q = 0
  · subst hq0
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  · simp only [hq0, ↓reduceDIte, List.mem_cons]
    by_cases hbq : b = q
    · exact Or.inl hbq
    · right
      have hblt : b < q := by omega
      have hlt : kmpPi P q hq < q := kmpPi_lt P q hq (by omega)
      have ⟨hpi_b, hpi_max⟩ := kmpPi_spec P q hq (by omega)
      have hbq_b : IsBorder P q hq b := isBorder_of_lt hq_b hb hblt
      have hb_le_pi : b ≤ kmpPi P q hq := hpi_max b hbq_b
      have hq'_b : IsBorder P len hlen (kmpPi P q hq) := isBorder_trans hq_b hpi_b
      exact borderChainFrom_complete P (kmpPi P q hq) (by omega) hq'_b b hb hb_le_pi
termination_by q

/-- **Theorem 2 (Border-Chain Completeness):** Iterating the KMP prefix function `π`
    enumerates ALL proper borders of `P[0 .. len - 1]` in strictly decreasing order. -/
theorem borderChain_complete {α : Type} [DecidableEq α] {m : Nat} (P : Fin m → α)
    (len : Nat) (hlen : len ≤ m) (h1 : 1 ≤ len) :
    StrictlyDecreasing (borderChain P len hlen h1) ∧
    ∀ b : Nat, b ∈ borderChain P len hlen h1 ↔ IsBorder P len hlen b := by
  have ⟨hpi_b, hpi_max⟩ := kmpPi_spec P len hlen h1
  refine ⟨borderChainFrom_strictlyDecreasing P _ _, ?_⟩
  intro b
  constructor
  · exact borderChainFrom_sound P _ _ hpi_b b
  · intro hb
    exact borderChainFrom_complete P _ _ hpi_b b hb (hpi_max b hb)

/-! ### Part 3: KMP Shift Soundness -/

/-- The pattern `P` occurs in text `T` starting at shift `s`. -/
structure MatchesAt {α : Type} {n m : Nat} (T : Fin n → α) (P : Fin m → α) (s : Nat) : Prop where
  bound : s + m ≤ n
  eq : ∀ i : Nat, (hi : i < m) → T ⟨s + i, by omega⟩ = P ⟨i, hi⟩

/-- The prefix `P[0 .. q - 1]` matches text `T` starting at shift `s`. -/
structure PrefixMatchesAt {α : Type} {n m : Nat} (T : Fin n → α) (P : Fin m → α) (s q : Nat) : Prop where
  bound : s + q ≤ n
  qle : q ≤ m
  eq : ∀ i : Nat, (hi : i < q) → T ⟨s + i, by omega⟩ = P ⟨i, by omega⟩

/-- **Theorem 3 (KMP Shift Soundness):** Suppose `P[0 .. q - 1]` matches `T` at shift `s`
    (with `1 ≤ q ≤ m`). Then NO intermediate shift `s'` strictly between `s` and
    `s + (q - π(q))` can be a valid match of `P` in `T`. -/
theorem kmp_shift_sound {α : Type} [DecidableEq α] {n m : Nat}
    (T : Fin n → α) (P : Fin m → α) (s q s' : Nat)
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hpref : PrefixMatchesAt T P s q)
    (hs1 : s < s') (hs2 : s' < s + (q - kmpPi P q hqm)) :
    ¬ MatchesAt T P s' := by
  intro hmatch
  have hpi_lt : kmpPi P q hqm < q := kmpPi_lt P q hqm hq1
  let d := s' - s
  let b := q - d
  have hb_gt : kmpPi P q hqm < b := by omega
  have hb_lt : b < q := by omega
  have hborder : IsBorder P q hqm b := by
    refine ⟨hb_lt, ?_⟩
    intro i hi
    have h1 := hmatch.eq i (by omega)
    have h2 := hpref.eq (q - b + i) (by omega)
    have hidx : s' + i = s + (q - b + i) := by omega
    rw [← h1, ← h2]
    congr 1
    exact Fin.ext hidx
  have hle : b ≤ kmpPi P q hqm := (kmpPi_spec P q hqm hq1).2 b hborder
  omega

#print axioms kmpPi_spec
#print axioms borderChain_complete
#print axioms kmp_shift_sound

end Algorithms.KmpPrefixFunction
