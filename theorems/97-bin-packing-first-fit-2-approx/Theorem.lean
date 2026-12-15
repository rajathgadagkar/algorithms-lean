/-
  Theorem 97: Bin Packing — Next-Fit & First-Fit 2-Approximation
  (Ullman 1971, Johnson 1973)

  Pure Lean 4 (zero external dependencies, zero sorry).
  Formalizes positive item sizes `0 < s ≤ C`, valid bin packings, `nextFit`, and `firstFit`,
  and proves:
    1. Volume Lower Bound: `listSum items ≤ C * opt.length` for every valid packing `opt`.
    2. Next-Fit Pairwise Fullness & 2-Approximation: every adjacent pair of bins sums to `> C`,
       yielding `(nextFit C items).length ≤ 2 * opt.length`.
    3. First-Fit Fullness & 2-Approximation: any two distinct bins sum to `> C` (so at most
       one bin has load `≤ C / 2`), yielding `(firstFit C items).length ≤ 2 * opt.length`.
-/

namespace Algorithms.BinPacking

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Total load across a list of bins. -/
def totalLoad (bins : List (List Nat)) : Nat :=
  listSum (bins.map listSum)

/-- All items have positive size at most the bin capacity `C`. -/
def ValidItems (C : Nat) (items : List Nat) : Prop :=
  ∀ s ∈ items, 0 < s ∧ s ≤ C

/-- A valid bin packing of `items` into bins of capacity `C`. -/
def ValidPacking (C : Nat) (items : List Nat) (bins : List (List Nat)) : Prop :=
  (∀ b ∈ bins, listSum b ≤ C) ∧ totalLoad bins = listSum items

/-- Every bin in a packing has strictly positive load. -/
def AllPositive (bins : List (List Nat)) : Prop :=
  ∀ b ∈ bins, 0 < listSum b

/-- Every adjacent pair of bins has combined load strictly exceeding `C`. -/
def AdjacentFull (C : Nat) : List (List Nat) → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: rest => C < listSum b1 + listSum b2 ∧ AdjacentFull C (b2 :: rest)

/-- Every pair of distinct bins has combined load strictly exceeding `C`. -/
def PairwiseFull (C : Nat) : List (List Nat) → Prop
  | [] => True
  | b :: bs => (∀ b' ∈ bs, C < listSum b + listSum b') ∧ PairwiseFull C bs

/-- Theorem 1 (Volume Lower Bound): for any valid packing `opt` of `items` into
    bins of capacity `C`, the total item size is at most `C * opt.length`. -/
theorem volume_lower_bound {C : Nat} {items : List Nat} {opt : List (List Nat)}
    (hopt : ValidPacking C items opt) :
    listSum items ≤ C * opt.length := by
  rw [← hopt.2]
  have hcap := hopt.1
  clear hopt
  induction opt with
  | nil => simp [totalLoad, listSum]
  | cons b bs ih =>
    simp only [totalLoad, List.map, listSum, List.length]
    have hb : listSum b ≤ C := hcap b (List.Mem.head bs)
    have hbs : totalLoad bs ≤ C * bs.length :=
      ih (fun b' hb' => hcap b' (List.Mem.tail b hb'))
    simp only [totalLoad] at hbs
    have hmul : C * (bs.length + 1) = C + C * bs.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    omega

/-- Pairwise fullness implies adjacent fullness. -/
theorem pairwiseFull_implies_adjacentFull {C : Nat} :
    ∀ bins : List (List Nat), PairwiseFull C bins → AdjacentFull C bins
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b2 :: rest, ⟨h1, h2⟩ =>
    ⟨h1 b2 (List.Mem.head rest), pairwiseFull_implies_adjacentFull (b2 :: rest) h2⟩

/-- From `PairwiseFull C bins`, at most one bin has load `≤ C / 2`:
    specifically, if `b1` precedes `b2` in `bins` (via `PairwiseFull`), they cannot
    both have load `≤ C / 2`. -/
theorem at_most_one_half_full {C : Nat} {bins : List (List Nat)}
    (hp : PairwiseFull C bins) :
    ∀ i j (hi : i < bins.length) (hj : j < bins.length), i < j →
      ¬ (listSum (bins[i]) ≤ C / 2 ∧ listSum (bins[j]) ≤ C / 2) := by
  induction bins with
  | nil => intro i _ hi; cases hi
  | cons b bs ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem : bs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ bs := List.getElem_mem _
        have hgt : C < listSum b + listSum (bs[j']'(Nat.lt_of_succ_lt_succ hj)) := hp.1 _ hmem
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hp.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Key pairing lemma: for any non-empty list of positively loaded bins satisfying
    `AdjacentFull C bins`, `C * (bins.length / 2) < totalLoad bins`. -/
theorem adjacentFull_load_lower_bound {C : Nat} :
    ∀ bins : List (List Nat), bins ≠ [] → AllPositive bins → AdjacentFull C bins →
      C * (bins.length / 2) < totalLoad bins
  | [], hne, _, _ => absurd rfl hne
  | [b], _, hpos, _ => by
    have hb : 0 < listSum b := hpos b (List.Mem.head [])
    simp only [List.length, totalLoad, List.map, listSum]
    omega
  | [b1, b2], _, _, ⟨h12, _⟩ => by
    simp only [List.length, totalLoad, List.map, listSum]
    omega
  | b1 :: b2 :: b3 :: rest, _, hpos, ⟨h12, ⟨h23, hrest⟩⟩ => by
    have hpos_tail : AllPositive (b3 :: rest) :=
      fun b hb => hpos b (List.Mem.tail b1 (List.Mem.tail b2 hb))
    have ih := adjacentFull_load_lower_bound (b3 :: rest) (by simp) hpos_tail hrest
    simp only [List.length, totalLoad, List.map, listSum] at ih ⊢
    have hdiv : (rest.length + 1 + 1 + 1) / 2 = (rest.length + 1) / 2 + 1 := by omega
    rw [hdiv, Nat.mul_succ]
    omega

/-- General 2-approximation corollary from `AdjacentFull` + `AllPositive` + `ValidPacking`. -/
theorem two_approx_of_adjacentFull {C : Nat} {items : List Nat}
    {bins opt : List (List Nat)}
    (hload : totalLoad bins = listSum items)
    (hpos : AllPositive bins)
    (hadj : AdjacentFull C bins)
    (hopt : ValidPacking C items opt) :
    bins.length ≤ 2 * opt.length := by
  cases bins with
  | nil => simp
  | cons b bs =>
    have hlb := adjacentFull_load_lower_bound (b :: bs) (by simp) hpos hadj
    have hvol := volume_lower_bound hopt
    rw [hload] at hlb
    have hlt : C * ((b :: bs).length / 2) < C * opt.length := Nat.lt_of_lt_of_le hlb hvol
    have hdiv_lt : (b :: bs).length / 2 < opt.length := by
      by_cases hC : C = 0
      · subst hC; simp at hlt
      · exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hC)).mp hlt
    omega

/-! ### Next-Fit Algorithm -/

/-- Single step of Next-Fit: place `s` into the current (head) bin if it fits,
    otherwise open a new bin `[s]` at the head. -/
def nextFitStep (C : Nat) (bins : List (List Nat)) (s : Nat) : List (List Nat) :=
  match bins with
  | [] => [[s]]
  | b :: bs =>
    if listSum b + s ≤ C then (s :: b) :: bs
    else [s] :: b :: bs

/-- Next-Fit bin packing algorithm. -/
def nextFit (C : Nat) (items : List Nat) : List (List Nat) :=
  items.foldl (nextFitStep C) []

theorem nextFitStep_invariants {C s : Nat} (hs_pos : 0 < s) (hs_le : s ≤ C)
    {bins : List (List Nat)}
    (hcap : ∀ b ∈ bins, listSum b ≤ C)
    (hpos : AllPositive bins)
    (hadj : AdjacentFull C bins) :
    (∀ b ∈ nextFitStep C bins s, listSum b ≤ C) ∧
    AllPositive (nextFitStep C bins s) ∧
    AdjacentFull C (nextFitStep C bins s) ∧
    totalLoad (nextFitStep C bins s) = totalLoad bins + s := by
  cases bins with
  | nil =>
    simp only [nextFitStep, AllPositive, AdjacentFull, totalLoad, List.map, listSum]
    refine ⟨?_, ?_, trivial, by omega⟩
    · intro b hb; cases hb with
      | head => simp [listSum]; exact hs_le
      | tail _ h => cases h
    · intro b hb; cases hb with
      | head => simp [listSum]; exact hs_pos
      | tail _ h => cases h
  | cons b bs =>
    simp only [nextFitStep]
    split
    · rename_i hfit
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b' hb'; cases hb' with
        | head => simp only [listSum]; omega
        | tail _ h => exact hcap b' (List.Mem.tail b h)
      · intro b' hb'; cases hb' with
        | head => simp only [listSum]; omega
        | tail _ h => exact hpos b' (List.Mem.tail b h)
      · cases bs with
        | nil => trivial
        | cons b2 bs' =>
          refine ⟨?_, hadj.2⟩
          have h12 := hadj.1
          simp only [listSum]
          omega
      · simp only [totalLoad, List.map, listSum]; omega
    · rename_i hnofit
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b' hb'; cases hb' with
        | head => simp [listSum]; exact hs_le
        | tail _ h => exact hcap b' h
      · intro b' hb'; cases hb' with
        | head => simp [listSum]; exact hs_pos
        | tail _ h => exact hpos b' h
      · refine ⟨?_, hadj⟩
        simp only [listSum]
        omega
      · simp only [totalLoad, List.map, listSum]; omega

theorem nextFit_invariants {C : Nat} {items : List Nat} (hvalid : ValidItems C items) :
    ValidPacking C items (nextFit C items) ∧
    AllPositive (nextFit C items) ∧
    AdjacentFull C (nextFit C items) := by
  have hgen : ∀ (xs : List Nat) (acc : List (List Nat)),
      ValidItems C xs →
      (∀ b ∈ acc, listSum b ≤ C) →
      AllPositive acc →
      AdjacentFull C acc →
      (∀ b ∈ xs.foldl (nextFitStep C) acc, listSum b ≤ C) ∧
      AllPositive (xs.foldl (nextFitStep C) acc) ∧
      AdjacentFull C (xs.foldl (nextFitStep C) acc) ∧
      totalLoad (xs.foldl (nextFitStep C) acc) = totalLoad acc + listSum xs := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hcap hpos hadj
      simp [listSum]
      exact ⟨hcap, hpos, hadj⟩
    | cons s rest ih =>
      intro acc hv hcap hpos hadj
      have ⟨hs_pos, hs_le⟩ := hv s (List.Mem.head rest)
      have hv_rest : ValidItems C rest := fun x hx => hv x (List.Mem.tail s hx)
      have ⟨hcap', hpos', hadj', hload'⟩ :=
        nextFitStep_invariants hs_pos hs_le hcap hpos hadj
      have ⟨h1, h2, h3, h4⟩ := ih (nextFitStep C acc s) hv_rest hcap' hpos' hadj'
      simp only [List.foldl_cons, listSum]
      refine ⟨h1, h2, h3, ?_⟩
      omega
  have ⟨h1, h2, h3, h4⟩ := hgen items [] hvalid
    (fun _ h => by cases h) (fun _ h => by cases h) trivial
  simp only [totalLoad, List.map, listSum, Nat.zero_add] at h4
  exact ⟨⟨h1, h4⟩, h2, h3⟩

/-- Theorem 2 (Next-Fit Pairwise Fullness & 2-Approximation):
    Every adjacent pair of Next-Fit bins sums to `> C`, and for any valid packing `opt`,
    `(nextFit C items).length ≤ 2 * opt.length`. -/
theorem nextFit_two_approx {C : Nat} {items : List Nat} {opt : List (List Nat)}
    (hvalid : ValidItems C items) (hopt : ValidPacking C items opt) :
    AdjacentFull C (nextFit C items) ∧ (nextFit C items).length ≤ 2 * opt.length := by
  have ⟨hpack, hpos, hadj⟩ := nextFit_invariants hvalid
  exact ⟨hadj, two_approx_of_adjacentFull hpack.2 hpos hadj hopt⟩

/-! ### First-Fit Algorithm -/

/-- Insert item `s` into the first bin where it fits, or open a new bin `[s]` at the end. -/
def firstFitInsert (C : Nat) (s : Nat) : List (List Nat) → List (List Nat)
  | [] => [[s]]
  | b :: bs =>
    if listSum b + s ≤ C then (s :: b) :: bs
    else b :: firstFitInsert C s bs

/-- First-Fit bin packing algorithm. -/
def firstFit (C : Nat) (items : List Nat) : List (List Nat) :=
  items.foldl (fun bins s => firstFitInsert C s bins) []

theorem firstFitInsert_mem_bound {C s : Nat} (bs : List (List Nat)) :
    ∀ b' ∈ firstFitInsert C s bs, b' = [s] ∨ ∃ b0 ∈ bs, listSum b0 ≤ listSum b' := by
  induction bs with
  | nil =>
    intro b' hb'
    simp only [firstFitInsert] at hb'
    cases hb' with
    | head => exact Or.inl rfl
    | tail _ h => cases h
  | cons b rest ih =>
    intro b' hb'
    simp only [firstFitInsert] at hb'
    split at hb'
    · cases hb' with
      | head =>
        exact Or.inr ⟨b, List.Mem.head rest, by simp only [listSum]; omega⟩
      | tail _ h =>
        exact Or.inr ⟨b', List.Mem.tail b h, Nat.le_refl _⟩
    · cases hb' with
      | head =>
        exact Or.inr ⟨b, List.Mem.head rest, Nat.le_refl _⟩
      | tail _ h =>
        rcases ih b' h with rfl | ⟨b0, hb0, hle⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b0, List.Mem.tail b hb0, hle⟩

theorem firstFitInsert_invariants {C s : Nat} (hs_pos : 0 < s) (hs_le : s ≤ C)
    (bins : List (List Nat))
    (hcap : ∀ b ∈ bins, listSum b ≤ C)
    (hpos : AllPositive bins)
    (hpair : PairwiseFull C bins) :
    (∀ b ∈ firstFitInsert C s bins, listSum b ≤ C) ∧
    AllPositive (firstFitInsert C s bins) ∧
    PairwiseFull C (firstFitInsert C s bins) ∧
    totalLoad (firstFitInsert C s bins) = totalLoad bins + s := by
  induction bins with
  | nil =>
    simp only [firstFitInsert, AllPositive, PairwiseFull, totalLoad, List.map, listSum]
    refine ⟨?_, ?_, ⟨(fun _ h => nomatch h), trivial⟩, by omega⟩
    · intro b hb; cases hb with
      | head => simp [listSum]; exact hs_le
      | tail _ h => cases h
    · intro b hb; cases hb with
      | head => simp [listSum]; exact hs_pos
      | tail _ h => cases h
  | cons b bs ih =>
    simp only [firstFitInsert]
    split
    · rename_i hfit
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b' hb'; cases hb' with
        | head => simp only [listSum]; omega
        | tail _ h => exact hcap b' (List.Mem.tail b h)
      · intro b' hb'; cases hb' with
        | head => simp only [listSum]; omega
        | tail _ h => exact hpos b' (List.Mem.tail b h)
      · refine ⟨?_, hpair.2⟩
        intro b' hb'
        have hgt := hpair.1 b' hb'
        simp only [listSum]
        omega
      · simp only [totalLoad, List.map, listSum]; omega
    · rename_i hnofit
      have ⟨hcap_bs, hpos_bs, hpair_bs, hload_bs⟩ :=
        ih (fun b' hb' => hcap b' (List.Mem.tail b hb'))
           (fun b' hb' => hpos b' (List.Mem.tail b hb'))
           hpair.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b' hb'; cases hb' with
        | head => exact hcap b (List.Mem.head bs)
        | tail _ h => exact hcap_bs b' h
      · intro b' hb'; cases hb' with
        | head => exact hpos b (List.Mem.head bs)
        | tail _ h => exact hpos_bs b' h
      · refine ⟨?_, hpair_bs⟩
        intro b' hb'
        rcases firstFitInsert_mem_bound bs b' hb' with rfl | ⟨b0, hb0, hle⟩
        · simp only [listSum]; omega
        · have hgt := hpair.1 b0 hb0
          omega
      · simp only [totalLoad, List.map, listSum] at hload_bs ⊢
        omega

theorem firstFit_invariants {C : Nat} {items : List Nat} (hvalid : ValidItems C items) :
    ValidPacking C items (firstFit C items) ∧
    AllPositive (firstFit C items) ∧
    PairwiseFull C (firstFit C items) := by
  have hgen : ∀ (xs : List Nat) (acc : List (List Nat)),
      ValidItems C xs →
      (∀ b ∈ acc, listSum b ≤ C) →
      AllPositive acc →
      PairwiseFull C acc →
      (∀ b ∈ xs.foldl (fun bins s => firstFitInsert C s bins) acc, listSum b ≤ C) ∧
      AllPositive (xs.foldl (fun bins s => firstFitInsert C s bins) acc) ∧
      PairwiseFull C (xs.foldl (fun bins s => firstFitInsert C s bins) acc) ∧
      totalLoad (xs.foldl (fun bins s => firstFitInsert C s bins) acc) =
        totalLoad acc + listSum xs := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hcap hpos hpair
      simp [listSum]
      exact ⟨hcap, hpos, hpair⟩
    | cons s rest ih =>
      intro acc hv hcap hpos hpair
      have ⟨hs_pos, hs_le⟩ := hv s (List.Mem.head rest)
      have hv_rest : ValidItems C rest := fun x hx => hv x (List.Mem.tail s hx)
      have ⟨hcap', hpos', hpair', hload'⟩ :=
        firstFitInsert_invariants hs_pos hs_le acc hcap hpos hpair
      have ⟨h1, h2, h3, h4⟩ := ih (firstFitInsert C s acc) hv_rest hcap' hpos' hpair'
      simp only [List.foldl_cons, listSum]
      refine ⟨h1, h2, h3, ?_⟩
      omega
  have ⟨h1, h2, h3, h4⟩ := hgen items [] hvalid
    (fun _ h => by cases h) (fun _ h => by cases h) trivial
  simp only [totalLoad, List.map, listSum, Nat.zero_add] at h4
  exact ⟨⟨h1, h4⟩, h2, h3⟩

/-- Theorem 3 (First-Fit Fullness & 2-Approximation):
    Any two distinct First-Fit bins sum to `> C` (so at most one bin has load `≤ C / 2`),
    and for any valid packing `opt`, `(firstFit C items).length ≤ 2 * opt.length`. -/
theorem firstFit_two_approx {C : Nat} {items : List Nat} {opt : List (List Nat)}
    (hvalid : ValidItems C items) (hopt : ValidPacking C items opt) :
    PairwiseFull C (firstFit C items) ∧ (firstFit C items).length ≤ 2 * opt.length := by
  have ⟨hpack, hpos, hpair⟩ := firstFit_invariants hvalid
  have hadj := pairwiseFull_implies_adjacentFull (firstFit C items) hpair
  exact ⟨hpair, two_approx_of_adjacentFull hpack.2 hpos hadj hopt⟩

#print axioms volume_lower_bound
#print axioms at_most_one_half_full
#print axioms nextFit_two_approx
#print axioms firstFit_two_approx

end Algorithms.BinPacking
