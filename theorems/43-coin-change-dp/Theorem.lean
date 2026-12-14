namespace Algorithms.CoinChangeDP

/-- Sum of coin values in a combination. -/
def sumCoins : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumCoins cs

/-- Every coin used in `combo` belongs to `coins`. -/
def AllIn (coins combo : List Nat) : Prop :=
  ∀ c, c ∈ combo → c ∈ coins

/-- A valid coin combination for `target` using denominations from `coins`. -/
def Valid (coins : List Nat) (target : Nat) (combo : List Nat) : Prop :=
  AllIn coins combo ∧ sumCoins combo = target

/-- Minimum of two optional natural numbers (`none` represents `+∞`). -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Shorter of two optional lists (`none` represents infeasible). -/
def optMinList : Option (List Nat) → Option (List Nat) → Option (List Nat)
  | none, y => y
  | x, none => x
  | some xs, some ys => if xs.length ≤ ys.length then some xs else some ys

theorem optMinList_map_length (x y : Option (List Nat)) :
    (optMinList x y).map List.length = optMin (x.map List.length) (y.map List.length) := by
  cases x with
  | none => cases y <;> rfl
  | some xs =>
    cases y with
    | none => rfl
    | some ys =>
      simp only [optMinList, optMin, Option.map_some]
      split
      · rename_i hle
        simp [Nat.min_eq_left hle]
      · rename_i hgt
        simp [Nat.min_eq_right (Nat.le_of_not_le hgt)]

/-- Best coin count over a list of candidate denominations `cs`. -/
def bestOverCoins (target : Nat) (f : ∀ t < target, Option Nat) : List Nat → Option Nat
  | [] => none
  | c :: cs =>
    let rest := bestOverCoins target f cs
    if h : 0 < c ∧ c ≤ target then
      optMin ((f (target - c) (by omega)).map (· + 1)) rest
    else
      rest

/-- Best witness coin list over a list of candidate denominations `cs`. -/
def bestWitnessOverCoins (target : Nat) (f : ∀ t < target, Option (List Nat)) :
    List Nat → Option (List Nat)
  | [] => none
  | c :: cs =>
    let rest := bestWitnessOverCoins target f cs
    if h : 0 < c ∧ c ≤ target then
      optMinList ((f (target - c) (by omega)).map (c :: ·)) rest
    else
      rest

/-- Dynamic programming recurrence for minimum number of coins summing to `target`. -/
def minCoins (coins : List Nat) (target : Nat) : Option Nat :=
  match target with
  | 0 => some 0
  | t + 1 => bestOverCoins (t + 1) (fun s _ => minCoins coins s) coins
termination_by target

/-- Dynamic programming witness returning an optimal list of coins summing to `target`. -/
def minCoinsWitness (coins : List Nat) (target : Nat) : Option (List Nat) :=
  match target with
  | 0 => some []
  | t + 1 => bestWitnessOverCoins (t + 1) (fun s _ => minCoinsWitness coins s) coins
termination_by target

theorem bestWitnessOverCoins_map_length (target : Nat)
    (fw : ∀ t < target, Option (List Nat)) (fc : ∀ t < target, Option Nat)
    (hmatch : ∀ t (ht : t < target), (fw t ht).map List.length = fc t ht) :
    ∀ cs : List Nat,
      (bestWitnessOverCoins target fw cs).map List.length = bestOverCoins target fc cs
  | [] => rfl
  | c :: cs => by
    simp only [bestWitnessOverCoins, bestOverCoins]
    split
    · rename_i h
      rw [optMinList_map_length, bestWitnessOverCoins_map_length target fw fc hmatch cs]
      have hlen :
          ((fw (target - c) (by omega)).map (c :: ·)).map List.length =
          (fc (target - c) (by omega)).map (· + 1) := by
        rw [← hmatch (target - c) (by omega)]
        cases fw (target - c) (by omega) <;> simp
      rw [hlen]
    · exact bestWitnessOverCoins_map_length target fw fc hmatch cs

/-- The length of `minCoinsWitness` always equals `minCoins`. -/
theorem minCoinsWitness_length (coins : List Nat) (target : Nat) :
    (minCoinsWitness coins target).map List.length = minCoins coins target := by
  induction target using Nat.strongRecOn with
  | ind target ih =>
    cases target with
    | zero =>
      simp [minCoinsWitness, minCoins]
    | succ t =>
      rw [minCoinsWitness.eq_def, minCoins.eq_def]
      exact bestWitnessOverCoins_map_length (t + 1)
        (fun s _ => minCoinsWitness coins s)
        (fun s _ => minCoins coins s)
        (fun s hs => ih s hs) coins

theorem bestWitnessOverCoins_valid (coins : List Nat) (target : Nat)
    (fw : ∀ t < target, Option (List Nat))
    (hvalid : ∀ t (ht : t < target) combo, fw t ht = some combo → Valid coins t combo) :
    ∀ cs : List Nat,
      (∀ c, c ∈ cs → c ∈ coins) →
      ∀ combo, bestWitnessOverCoins target fw cs = some combo → Valid coins target combo
  | [], _, combo, h => by simp [bestWitnessOverCoins] at h
  | c :: cs, hsub, combo, h => by
    simp only [bestWitnessOverCoins] at h
    have hc_in : c ∈ coins := hsub c (List.Mem.head cs)
    have hcs_sub : ∀ d, d ∈ cs → d ∈ coins := fun d hd => hsub d (List.Mem.tail c hd)
    split at h
    · rename_i hcond
      cases hfw : fw (target - c) (by omega) with
      | none =>
        simp only [hfw, Option.map_none, optMinList] at h
        exact bestWitnessOverCoins_valid coins target fw hvalid cs hcs_sub combo h
      | some subCombo =>
        have hsubValid : Valid coins (target - c) subCombo := hvalid (target - c) (by omega) subCombo hfw
        have hcandValid : Valid coins target (c :: subCombo) := by
          refine ⟨?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact hc_in
            | tail _ hx' => exact hsubValid.1 x hx'
          · simp only [sumCoins, hsubValid.2]
            omega
        cases hrest : bestWitnessOverCoins target fw cs with
        | none =>
          simp only [hfw, hrest, Option.map_some, optMinList] at h
          have heq : c :: subCombo = combo := Option.some.inj h
          subst heq
          exact hcandValid
        | some restCombo =>
          have hrestValid : Valid coins target restCombo :=
            bestWitnessOverCoins_valid coins target fw hvalid cs hcs_sub restCombo hrest
          simp only [hfw, hrest, Option.map_some, optMinList] at h
          split at h
          · have heq : c :: subCombo = combo := Option.some.inj h
            subst heq
            exact hcandValid
          · have heq : restCombo = combo := Option.some.inj h
            subst heq
            exact hrestValid
    · exact bestWitnessOverCoins_valid coins target fw hvalid cs hcs_sub combo h

/-- Every combination produced by `minCoinsWitness` is a valid coin change for `target`. -/
theorem minCoinsWitness_valid (coins : List Nat) (target : Nat) (combo : List Nat)
    (h : minCoinsWitness coins target = some combo) :
    Valid coins target combo := by
  induction target using Nat.strongRecOn generalizing combo with
  | ind target ih =>
    cases target with
    | zero =>
      simp only [minCoinsWitness] at h
      have heq : [] = combo := Option.some.inj h
      subst heq
      exact ⟨(fun _ hx => nomatch hx), rfl⟩
    | succ t =>
      rw [minCoinsWitness.eq_def] at h
      exact bestWitnessOverCoins_valid coins (t + 1)
        (fun s _ => minCoinsWitness coins s)
        (fun s hs c hc => ih s hs c hc)
        coins (fun _ hx => hx) combo h

/-- Soundness: if `minCoins coins target = some k`, there exists a valid combination of length `k`. -/
theorem minCoins_sound (coins : List Nat) (target k : Nat)
    (h : minCoins coins target = some k) :
    ∃ combo, Valid coins target combo ∧ combo.length = k := by
  have hlen := minCoinsWitness_length coins target
  rw [h] at hlen
  cases hw : minCoinsWitness coins target with
  | none => simp [hw] at hlen
  | some combo =>
    simp only [hw, Option.map_some] at hlen
    exact ⟨combo, minCoinsWitness_valid coins target combo hw, Option.some.inj hlen⟩

theorem optMin_le_left {a : Nat} {y : Option Nat} :
    ∃ k, optMin (some a) y = some k ∧ k ≤ a := by
  cases y with
  | none => exact ⟨a, rfl, Nat.le_refl a⟩
  | some b => exact ⟨Nat.min a b, rfl, Nat.min_le_left a b⟩

theorem optMin_le_right {x : Option Nat} {b : Nat} :
    ∃ k, optMin x (some b) = some k ∧ k ≤ b := by
  cases x with
  | none => exact ⟨b, rfl, Nat.le_refl b⟩
  | some a => exact ⟨Nat.min a b, rfl, Nat.min_le_right a b⟩

theorem bestOverCoins_le (target : Nat) (f : ∀ t < target, Option Nat) :
    ∀ cs : List Nat,
      ∀ c, c ∈ cs →
      ∀ (h : 0 < c ∧ c ≤ target) (k' : Nat),
        f (target - c) (by omega) = some k' →
        ∃ k, bestOverCoins target f cs = some k ∧ k ≤ k' + 1
  | [], _, hc, _, _, _ => by cases hc
  | d :: ds, c, hc, hcond, k', hf => by
    simp only [bestOverCoins]
    cases hc with
    | head =>
      simp only [hcond, hf, Option.map_some]
      exact optMin_le_left
    | tail _ hc' =>
      obtain ⟨k_rest, hrest, hle_rest⟩ := bestOverCoins_le target f ds c hc' hcond k' hf
      split
      · rw [hrest]
        obtain ⟨k, hk, hle⟩ := optMin_le_right (x := (f (target - d) (by omega)).map (· + 1)) (b := k_rest)
        exact ⟨k, hk, Nat.le_trans hle hle_rest⟩
      · exact ⟨k_rest, hrest, hle_rest⟩

/-- Existence and optimality: every valid combination implies `minCoins` returns `some k` with `k ≤ combo.length`. -/
theorem minCoins_exists_le (coins : List Nat) (hpos : ∀ c, c ∈ coins → 0 < c) :
    ∀ (target : Nat) (combo : List Nat),
      Valid coins target combo →
      ∃ k, minCoins coins target = some k ∧ k ≤ combo.length := by
  intro target
  induction target using Nat.strongRecOn with
  | ind target ih =>
    intro combo hvalid
    cases target with
    | zero =>
      exact ⟨0, by simp [minCoins], Nat.zero_le _⟩
    | succ t =>
      cases combo with
      | nil =>
        have hsum := hvalid.2
        simp [sumCoins] at hsum
      | cons c rest =>
        have hc_in : c ∈ coins := hvalid.1 c (List.Mem.head rest)
        have hc_pos : 0 < c := hpos c hc_in
        have hsum : c + sumCoins rest = t + 1 := hvalid.2
        have hc_le : c ≤ t + 1 := by omega
        have hrest_valid : Valid coins (t + 1 - c) rest := by
          refine ⟨?_, ?_⟩
          · intro x hx
            exact hvalid.1 x (List.Mem.tail c hx)
          · omega
        obtain ⟨k', hk', hle'⟩ := ih (t + 1 - c) (by omega) rest hrest_valid
        rw [minCoins.eq_def]
        obtain ⟨k, hk, hle⟩ := bestOverCoins_le (t + 1) (fun s _ => minCoins coins s)
          coins c hc_in ⟨hc_pos, hc_le⟩ k' hk'
        refine ⟨k, hk, ?_⟩
        simp only [List.length_cons]
        omega

/-- Optimality: if `minCoins coins target = some k`, then `k ≤ combo.length` for every valid combination. -/
theorem minCoins_optimal (coins : List Nat) (hpos : ∀ c, c ∈ coins → 0 < c)
    (target k : Nat) (h : minCoins coins target = some k) :
    ∀ combo, Valid coins target combo → k ≤ combo.length := by
  intro combo hvalid
  obtain ⟨k', hk', hle⟩ := minCoins_exists_le coins hpos target combo hvalid
  rw [h] at hk'
  have heq : k = k' := Option.some.inj hk'
  subst heq
  exact hle

/-- Completeness / Infeasibility: `minCoins coins target = none` iff no valid combination exists. -/
theorem minCoins_none_iff (coins : List Nat) (hpos : ∀ c, c ∈ coins → 0 < c) (target : Nat) :
    minCoins coins target = none ↔ ¬∃ combo, Valid coins target combo := by
  constructor
  · intro hnone ⟨combo, hvalid⟩
    obtain ⟨k, hk, _⟩ := minCoins_exists_le coins hpos target combo hvalid
    rw [hnone] at hk
    cases hk
  · intro hno
    cases h : minCoins coins target with
    | none => rfl
    | some k =>
      obtain ⟨combo, hvalid, _⟩ := minCoins_sound coins target k h
      exact False.elim (hno ⟨combo, hvalid⟩)

end Algorithms.CoinChangeDP

#print axioms Algorithms.CoinChangeDP.minCoinsWitness_valid
#print axioms Algorithms.CoinChangeDP.minCoinsWitness_length
#print axioms Algorithms.CoinChangeDP.minCoins_sound
#print axioms Algorithms.CoinChangeDP.minCoins_optimal
#print axioms Algorithms.CoinChangeDP.minCoins_none_iff
