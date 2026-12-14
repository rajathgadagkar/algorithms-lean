/-
  Theorem 20: Max-Flow Min-Cut Theorem & Ford–Fulkerson Augmenting Paths
  (Ford–Fulkerson 1956, Elias–Feinstein–Shannon 1956)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `flowValue_eq_netFlow`: For any valid flow `f` and any `s`-`t` cut `S`, the flow value
     equals the net flow crossing `S`.
  2. `weak_duality`: For every valid flow `f` and every `s`-`t` cut `S`,
     `flowValue N f ≤ cutCap N S`.
  3. `augment_flow` (Augmenting Path Lemma): If `t` is reachable from `s` in the residual
     graph of a valid flow `f`, then `f` can be augmented to a valid integer flow `f'` with
     `flowValue N f' = flowValue N f + 1`.
  4. `no_augmenting_path_implies_max_flow_min_cut`: If no augmenting path exists in the
     residual graph of a valid flow `f`, then the residual-reachable set `S` is an `s`-`t` cut
     with `flowValue N f = cutCap N S`, certifying that `f` is a maximum flow and `S` is a
     minimum `s`-`t` cut.
  5. `max_flow_min_cut_existence`: Every finite integer-capacity flow network admits a maximum
     integer flow `f` and a minimum `s`-`t` cut `S` achieving `flowValue N f = cutCap N S`.
-/

namespace Algorithms.MaxFlowMinCut

/-! ### Finite Summation Over `Fin n` -/

def sumBelow {n : Nat} (g : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk => sumBelow g k (Nat.le_of_succ_le hk) + g ⟨k, hk⟩

def sumFin {n : Nat} (g : Fin n → Int) : Int :=
  sumBelow g n (Nat.le_refl n)

private theorem sumBelow_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), sumBelow (fun _ : Fin n => (0 : Int)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    unfold sumBelow
    rw [sumBelow_zero k (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 :=
  sumBelow_zero n (Nat.le_refl n)

private theorem sumBelow_congr {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x = g x) :
    ∀ (k : Nat) (hk : k ≤ n), sumBelow f k hk = sumBelow g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold sumBelow
    rw [sumBelow_congr h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x = g x) :
    sumFin f = sumFin g :=
  sumBelow_congr h n (Nat.le_refl n)

private theorem sumBelow_add {n : Nat} (f g : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumBelow (fun x => f x + g x) k hk = sumBelow f k hk + sumBelow g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold sumBelow
    rw [sumBelow_add f g k (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  sumBelow_add f g n (Nat.le_refl n)

private theorem sumBelow_neg {n : Nat} (f : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n), sumBelow (fun x => -f x) k hk = -sumBelow f k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold sumBelow
    rw [sumBelow_neg f k (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun x => -f x) = -sumFin f :=
  sumBelow_neg f n (Nat.le_refl n)

private theorem sumBelow_le {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x ≤ g x) :
    ∀ (k : Nat) (hk : k ≤ n), sumBelow f k hk ≤ sumBelow g k hk
  | 0, _ => Int.le_refl 0
  | k + 1, hk => by
    unfold sumBelow
    have ih := sumBelow_le h k (Nat.le_of_succ_le hk)
    have hstep := h ⟨k, hk⟩
    omega

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ x, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  sumBelow_le h n (Nat.le_refl n)

private theorem sumBelow_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      (a.val < k → sumBelow (fun x => if x = a then c else 0) k hk = c) ∧
      (k ≤ a.val → sumBelow (fun x => if x = a then c else 0) k hk = 0)
  | 0, _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk => by
    have ih := sumBelow_ite_eq a c k (Nat.le_of_succ_le hk)
    constructor
    · intro hlt
      unfold sumBelow
      by_cases heq : k = a.val
      · have hka : (⟨k, hk⟩ : Fin n) = a := Fin.ext heq
        rw [ih.2 (Nat.le_of_eq heq), hka]
        simp
      · have hne : (⟨k, hk⟩ : Fin n) ≠ a := fun h => heq (congrArg Fin.val h)
        rw [ih.1 (by omega)]
        simp [hne]
    · intro hle
      unfold sumBelow
      have hne : (⟨k, hk⟩ : Fin n) ≠ a := fun h => by
        have : k = a.val := congrArg Fin.val h; omega
      rw [ih.2 (Nat.le_of_succ_le hle)]
      simp [hne]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    sumFin (fun x => if x = a then c else 0) = c :=
  (sumBelow_ite_eq a c n (Nat.le_refl n)).1 a.isLt

theorem sumFin_split {n : Nat} (P : Fin n → Bool) (f : Fin n → Int) :
    sumFin f = sumFin (fun x => if P x then f x else 0) +
               sumFin (fun x => if !P x then f x else 0) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  cases P x <;> simp

private theorem sumBelow_comm {n : Nat} (M : Fin n → Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumBelow (fun x => sumFin (fun y => M x y)) k hk =
      sumFin (fun y => sumBelow (fun x => M x y) k hk)
  | 0, _ => by
    unfold sumBelow
    rw [sumFin_zero]
  | k + 1, hk => by
    unfold sumBelow
    rw [sumBelow_comm M k (Nat.le_of_succ_le hk)]
    rw [← sumFin_add]

theorem sumFin_comm {n : Nat} (M : Fin n → Fin n → Int) :
    sumFin (fun x => sumFin (fun y => M x y)) =
    sumFin (fun y => sumFin (fun x => M x y)) :=
  sumBelow_comm M n (Nat.le_refl n)

/-- Any skew-symmetric matrix has total sum 0. -/
theorem sumFin_skew_zero {n : Nat} (M : Fin n → Fin n → Int)
    (hskew : ∀ x y : Fin n, M x y = -M y x) :
    sumFin (fun x => sumFin (fun y => M x y)) = 0 := by
  have h1 : sumFin (fun x => sumFin (fun y => M x y)) =
            sumFin (fun x => sumFin (fun y => -M y x)) := by
    apply sumFin_congr; intro x; apply sumFin_congr; intro y; exact hskew x y
  have h2 : sumFin (fun x => sumFin (fun y => -M y x)) =
            -sumFin (fun x => sumFin (fun y => M y x)) := by
    rw [← sumFin_neg]
    apply sumFin_congr; intro x; exact sumFin_neg (fun y => M y x)
  have h3 : sumFin (fun x => sumFin (fun y => M y x)) =
            sumFin (fun y => sumFin (fun x => M y x)) := sumFin_comm (fun x y => M y x)
  omega

/-! ### Flow Networks, Valid Flows, and `s`-`t` Cuts -/

/-- A flow network on `Fin n` with non-negative integer capacities, source `s`, and sink `t`. -/
structure FlowNetwork (n : Nat) where
  cap : Fin n → Fin n → Nat
  s : Fin n
  t : Fin n
  s_ne_t : s ≠ t

/-- An integer flow assignment `f u v` on `Fin n × Fin n`. -/
abbrev Flow (n : Nat) := Fin n → Fin n → Int

/-- A valid integer flow satisfies skew-symmetry, capacity bounds, and flow conservation
    at all intermediate vertices. -/
structure IsValidFlow {n : Nat} (N : FlowNetwork n) (f : Flow n) : Prop where
  skew : ∀ u v : Fin n, f u v = -f v u
  cap_bound : ∀ u v : Fin n, f u v ≤ (N.cap u v : Int)
  conserve : ∀ v : Fin n, v ≠ N.s → v ≠ N.t → sumFin (fun u => f v u) = 0

/-- An `s`-`t` cut is a vertex partition `S : Fin n → Bool` with `s ∈ S` and `t ∉ S`. -/
def IsSTCut {n : Nat} (N : FlowNetwork n) (S : Fin n → Bool) : Prop :=
  S N.s = true ∧ S N.t = false

/-- The value of a flow `f`: total net flow leaving the source `s`. -/
def flowValue {n : Nat} (N : FlowNetwork n) (f : Flow n) : Int :=
  sumFin (fun v => f N.s v)

/-- Net flow crossing cut `S` (from `S` to `V \ S`). -/
def netFlow {n : Nat} (f : Flow n) (S : Fin n → Bool) : Int :=
  sumFin (fun u => if S u then sumFin (fun v => if !S v then f u v else 0) else 0)

/-- Capacity of cut `S`: sum of capacities of edges `(u, v)` with `u ∈ S` and `v ∉ S`. -/
def cutCap {n : Nat} (N : FlowNetwork n) (S : Fin n → Bool) : Int :=
  sumFin (fun u => if S u then sumFin (fun v => if !S v then (N.cap u v : Int) else 0) else 0)

/-- The zero flow is always valid and has value 0. -/
def zeroFlow {n : Nat} : Flow n := fun _ _ => 0

theorem isValidFlow_zero {n : Nat} (N : FlowNetwork n) : IsValidFlow N zeroFlow where
  skew := fun _ _ => rfl
  cap_bound := fun u v => Int.natCast_nonneg (N.cap u v)
  conserve := fun _ _ _ => sumFin_zero

theorem flowValue_zero {n : Nat} (N : FlowNetwork n) : flowValue N zeroFlow = 0 :=
  sumFin_zero

/-! ### Theorem 1: Flow–Cut Identity and Weak Duality -/

/-- Flow–Cut Identity: For any valid flow `f` and any `s`-`t` cut `S`,
    `flowValue N f = netFlow f S`. -/
theorem flowValue_eq_netFlow {n : Nat} (N : FlowNetwork n) (f : Flow n) (S : Fin n → Bool)
    (hf : IsValidFlow N f) (hS : IsSTCut N S) :
    flowValue N f = netFlow f S := by
  -- Step 1: sum_{u ∈ S} sum_v f u v = flowValue N f
  have hleft : sumFin (fun u => if S u then sumFin (fun v => f u v) else 0) = flowValue N f := by
    have hcongr : sumFin (fun u => if S u then sumFin (fun v => f u v) else 0) =
                  sumFin (fun u => if u = N.s then flowValue N f else 0) := by
      apply sumFin_congr
      intro u
      by_cases hus : u = N.s
      · subst hus; simp [hS.1, flowValue]
      · simp only [hus, ↓reduceIte]
        cases hSu : S u
        · rfl
        · have hut : u ≠ N.t := by
            intro h; subst h; rw [hS.2] at hSu; exact Bool.noConfusion hSu
          exact hf.conserve u hus hut
    rw [hcongr, sumFin_ite_eq]
  -- Step 2: split inner sum into v ∈ S and v ∉ S
  have hsplit : sumFin (fun u => if S u then sumFin (fun v => f u v) else 0) =
      sumFin (fun u => if S u then sumFin (fun v => if S v then f u v else 0) else 0) +
      netFlow f S := by
    rw [netFlow, ← sumFin_add]
    apply sumFin_congr
    intro u
    cases S u
    · simp
    · simp only [↓reduceIte]
      exact sumFin_split S (fun v => f u v)
  -- Step 3: internal sum over S × S vanishes by skew-symmetry
  have hinternal : sumFin (fun u => if S u then sumFin (fun v => if S v then f u v else 0) else 0) = 0 := by
    let M : Fin n → Fin n → Int := fun u v => if S u then (if S v then f u v else 0) else 0
    have hM_eq : sumFin (fun u => if S u then sumFin (fun v => if S v then f u v else 0) else 0) =
                 sumFin (fun u => sumFin (fun v => M u v)) := by
      apply sumFin_congr
      intro u
      cases hSu : S u
      · simp [M, hSu, sumFin_zero]
      · simp [M, hSu]
    rw [hM_eq]
    apply sumFin_skew_zero
    intro u v
    cases hSu : S u <;> cases hSv : S v <;> simp [M, hSu, hSv, hf.skew u v]
  omega

/-- Theorem 1 (Weak Duality): For every valid flow `f` and every `s`-`t` cut `S`,
    `flowValue N f ≤ cutCap N S`. -/
theorem weak_duality {n : Nat} (N : FlowNetwork n) (f : Flow n) (S : Fin n → Bool)
    (hf : IsValidFlow N f) (hS : IsSTCut N S) :
    flowValue N f ≤ cutCap N S := by
  rw [flowValue_eq_netFlow N f S hf hS]
  apply sumFin_le
  intro u
  cases S u
  · exact Int.le_refl 0
  · simp only [↓reduceIte]
    apply sumFin_le
    intro v
    cases S v
    · exact hf.cap_bound u v
    · exact Int.le_refl 0

/-! ### Residual Graph, Simple Augmenting Paths, and Augmentation -/

/-- Residual capacity of directed pair `(u, v)` under flow `f`. -/
def resCap {n : Nat} (N : FlowNetwork n) (f : Flow n) (u v : Fin n) : Int :=
  (N.cap u v : Int) - f u v

/-- Residual graph adjacency: edge `(u, v)` exists iff residual capacity is strictly positive. -/
def resAdj {n : Nat} (N : FlowNetwork n) (f : Flow n) (u v : Fin n) : Bool :=
  decide (0 < resCap N f u v)

/-- Reachability in the residual graph of `f`. -/
inductive ResReachable {n : Nat} (N : FlowNetwork n) (f : Flow n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : ResReachable N f u u
  | step {u v w : Fin n} :
      ResReachable N f u v → resAdj N f v w = true → ResReachable N f u w

/-- A simple (`Nodup`) directed path from `a` to `b` in the residual graph of `f`. -/
inductive SimpleResPath {n : Nat} (N : FlowNetwork n) (f : Flow n) :
    Fin n → Fin n → List (Fin n) → Prop where
  | single (u : Fin n) : SimpleResPath N f u u [u]
  | cons {u v w : Fin n} {rest : List (Fin n)} :
      resAdj N f u v = true → u ∉ rest → SimpleResPath N f v w rest →
      SimpleResPath N f u w (u :: rest)

private theorem simpleResPath_head_mem {n : Nat} {N : FlowNetwork n} {f : Flow n}
    {a b : Fin n} {p : List (Fin n)} (hp : SimpleResPath N f a b p) : a ∈ p := by
  cases hp <;> simp

private theorem simpleResPath_prefix_sub {n : Nat} {N : FlowNetwork n} {f : Flow n}
    {a b x : Fin n} {p : List (Fin n)} (hp : SimpleResPath N f a b p) (hx : x ∈ p) :
    ∃ q : List (Fin n), SimpleResPath N f a x q ∧ ∀ z, z ∈ q → z ∈ p := by
  induction hp with
  | single =>
    simp at hx; subst hx
    exact ⟨[x], SimpleResPath.single x, fun _ hz => hz⟩
  | @cons u v w rest hedge hnotin hp' ih =>
    simp at hx
    rcases hx with rfl | hx'
    · exact ⟨[x], SimpleResPath.single x, fun z hz => by simp at hz; subst hz; simp⟩
    · rcases ih hx' with ⟨q, hq, hsub⟩
      have hu_notin_q : u ∉ q := fun h => hnotin (hsub u h)
      exact ⟨u :: q, SimpleResPath.cons hedge hu_notin_q hq, fun z hz => by
        simp at hz
        rcases hz with rfl | hz'
        · simp
        · exact List.mem_cons_of_mem _ (hsub z hz')⟩

private theorem simpleResPath_append_fresh {n : Nat} {N : FlowNetwork n} {f : Flow n}
    {a b c : Fin n} {p : List (Fin n)} (hp : SimpleResPath N f a b p)
    (hedge : resAdj N f b c = true) (hfresh : c ∉ p) :
    SimpleResPath N f a c (p ++ [c]) := by
  induction hp with
  | single u =>
    have hne : u ≠ c := fun h => hfresh (by simp [h])
    exact SimpleResPath.cons hedge (by simp [hne]) (SimpleResPath.single c)
  | @cons u v w rest h_uv hu_rest hp' ih =>
    have hc_not_rest : c ∉ rest := fun h => hfresh (List.mem_cons_of_mem _ h)
    have huc : u ≠ c := fun h => hfresh (by simp [h])
    have hu_not_app : u ∉ rest ++ [c] := by
      simp [hu_rest, huc]
    exact SimpleResPath.cons h_uv hu_not_app (ih hedge hc_not_rest)

/-- Every residual-reachable pair is connected by a simple (`Nodup`) residual path. -/
theorem exists_simpleResPath {n : Nat} {N : FlowNetwork n} {f : Flow n} {a b : Fin n}
    (h : ResReachable N f a b) : ∃ p : List (Fin n), SimpleResPath N f a b p := by
  induction h with
  | refl => exact ⟨[a], SimpleResPath.single a⟩
  | step hprev hedge ih =>
    rename_i u v
    rcases ih with ⟨p, hp⟩
    by_cases hmem : v ∈ p
    · rcases simpleResPath_prefix_sub hp hmem with ⟨q, hq, _⟩
      exact ⟨q, hq⟩
    · exact ⟨p ++ [v], simpleResPath_append_fresh hp hedge hmem⟩

/-- Single directed edge unit augmentation (`+1` on `(x, y)`, `-1` on `(y, x)`). -/
def unitEdgeDelta {n : Nat} (x y u v : Fin n) : Int :=
  if u = x ∧ v = y then 1 else if u = y ∧ v = x then -1 else 0

/-- Unit augmentation along a vertex path `p`. -/
def pathDelta {n : Nat} : List (Fin n) → Fin n → Fin n → Int
  | [], _, _ => 0
  | [_], _, _ => 0
  | x :: y :: rest, u, v => unitEdgeDelta x y u v + pathDelta (y :: rest) u v

private theorem unitEdgeDelta_skew {n : Nat} {x y : Fin n} (hne : x ≠ y) (u v : Fin n) :
    unitEdgeDelta x y u v = -unitEdgeDelta x y v u := by
  unfold unitEdgeDelta
  by_cases h1 : u = x ∧ v = y
  · rcases h1 with ⟨rfl, rfl⟩
    have h2 : ¬(v = u ∧ u = v) := fun ⟨h, _⟩ => hne h.symm
    simp [h2]
  · by_cases h2 : u = y ∧ v = x
    · rcases h2 with ⟨rfl, rfl⟩
      have h1' : ¬(u = v ∧ v = u) := fun ⟨h, _⟩ => hne h.symm
      simp [h1']
    · have h1r : ¬(v = x ∧ u = y) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
      have h2r : ¬(v = y ∧ u = x) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
      simp [h1, h2, h1r, h2r]

private theorem unitEdgeDelta_row_sum {n : Nat} {x y : Fin n} (hne : x ≠ y) (u : Fin n) :
    sumFin (fun v => unitEdgeDelta x y u v) =
    (if u = x then (1 : Int) else 0) - (if u = y then (1 : Int) else 0) := by
  by_cases hux : u = x
  · subst hux
    have hcongr : sumFin (fun v => unitEdgeDelta u y u v) =
                  sumFin (fun v => if v = y then (1 : Int) else 0) := by
      apply sumFin_congr
      intro v
      unfold unitEdgeDelta
      by_cases hvy : v = y
      · subst hvy; simp
      · simp [hvy, hne]
    rw [hcongr, sumFin_ite_eq]
    simp [hne]
  · by_cases huy : u = y
    · subst huy
      have hcongr : sumFin (fun v => unitEdgeDelta x u u v) =
                    sumFin (fun v => if v = x then (-1 : Int) else 0) := by
        apply sumFin_congr
        intro v
        unfold unitEdgeDelta
        by_cases hvx : v = x
        · subst hvx; simp [hne.symm]
        · simp [hvx, hne.symm]
      rw [hcongr, sumFin_ite_eq]
      simp [hux]
    · have hcongr : sumFin (fun v => unitEdgeDelta x y u v) = sumFin (fun _ : Fin n => (0 : Int)) := by
        apply sumFin_congr
        intro v
        simp [unitEdgeDelta, hux, huy]
      rw [hcongr, sumFin_zero]
      simp [hux, huy]

private theorem pathDelta_zero_of_notin {n : Nat} {p : List (Fin n)} {u v : Fin n}
    (h : u ∉ p ∨ v ∉ p) : pathDelta p u v = 0 := by
  match p with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    unfold pathDelta
    have hunit : unitEdgeDelta x y u v = 0 := by
      unfold unitEdgeDelta
      have h1 : ¬(u = x ∧ v = y) := by
        rintro ⟨rfl, rfl⟩
        rcases h with hu | hv
        · exact hu (by simp)
        · exact hv (by simp)
      have h2 : ¬(u = y ∧ v = x) := by
        rintro ⟨rfl, rfl⟩
        rcases h with hu | hv
        · exact hu (by simp)
        · exact hv (by simp)
      simp [h1, h2]
    have htail : u ∉ y :: rest ∨ v ∉ y :: rest := by
      rcases h with hu | hv
      · exact Or.inl (fun hm => hu (List.mem_cons_of_mem _ hm))
      · exact Or.inr (fun hm => hv (List.mem_cons_of_mem _ hm))
    rw [hunit, pathDelta_zero_of_notin htail]
    rfl

private theorem simpleResPath_delta_props {n : Nat} {N : FlowNetwork n} {f : Flow n}
    {a b : Fin n} {p : List (Fin n)} (hp : SimpleResPath N f a b p) :
    (∀ u v : Fin n, pathDelta p u v = -pathDelta p v u) ∧
    (∀ u : Fin n, sumFin (fun v => pathDelta p u v) =
      (if u = a then (1 : Int) else 0) - (if u = b then (1 : Int) else 0)) ∧
    (∀ u v : Fin n, pathDelta p u v ≤ 0 ∨ (pathDelta p u v = 1 ∧ resAdj N f u v = true)) := by
  induction hp with
  | single u =>
    refine ⟨fun _ _ => rfl, ?_, fun _ _ => Or.inl (Int.le_refl 0)⟩
    intro x
    change sumFin (fun _ => (0 : Int)) = _
    rw [sumFin_zero]
    by_cases h : x = u <;> simp [h]
  | @cons x y z rest hxy hx_notin hp' ih =>
    rcases ih with ⟨hskew', hrow', hcap'⟩
    have hy_mem : y ∈ rest := simpleResPath_head_mem hp'
    have hxy_ne : x ≠ y := fun h => hx_notin (h ▸ hy_mem)
    -- Rewrite rest as y :: tail for pathDelta unfolding
    have hp_eq : ∀ u v, pathDelta (x :: rest) u v = unitEdgeDelta x y u v + pathDelta rest u v := by
      intro u v
      cases hp' with
      | single => rfl
      | cons _ _ _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      rw [hp_eq u v, hp_eq v u, unitEdgeDelta_skew hxy_ne u v, hskew' u v]
      omega
    · intro u
      have hcongr : sumFin (fun v => pathDelta (x :: rest) u v) =
                    sumFin (fun v => unitEdgeDelta x y u v + pathDelta rest u v) :=
        sumFin_congr (fun v => hp_eq u v)
      rw [hcongr, sumFin_add, unitEdgeDelta_row_sum hxy_ne u, hrow' u]
      omega
    · intro u v
      rw [hp_eq u v]
      by_cases h1 : u = x ∧ v = y
      · rcases h1 with ⟨rfl, rfl⟩
        have hrest0 : pathDelta rest u v = 0 := pathDelta_zero_of_notin (Or.inl hx_notin)
        rw [hrest0]
        right
        simp [unitEdgeDelta, hxy]
      · by_cases h2 : u = y ∧ v = x
        · rcases h2 with ⟨rfl, rfl⟩
          have hrest0 : pathDelta rest u v = 0 := pathDelta_zero_of_notin (Or.inr hx_notin)
          rw [hrest0]
          left
          simp [unitEdgeDelta, hxy_ne.symm]
        · have hunit0 : unitEdgeDelta x y u v = 0 := by simp [unitEdgeDelta, h1, h2]
          rw [hunit0, Int.zero_add]
          exact hcap' u v

/-- Theorem 2 (Augmenting Path Lemma):
    If `t` is reachable from `s` in the residual graph of a valid integer flow `f`,
    then `f` can be augmented to a valid integer flow `f'` with `flowValue N f' = flowValue N f + 1`. -/
theorem augment_flow {n : Nat} (N : FlowNetwork n) (f : Flow n)
    (hf : IsValidFlow N f) (hreach : ResReachable N f N.s N.t) :
    ∃ f' : Flow n, IsValidFlow N f' ∧ flowValue N f' = flowValue N f + 1 := by
  rcases exists_simpleResPath hreach with ⟨p, hp⟩
  rcases simpleResPath_delta_props hp with ⟨hskew, hrow, hcap⟩
  let f' : Flow n := fun u v => f u v + pathDelta p u v
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
  · -- skew-symmetry
    intro u v
    simp only [f']
    rw [hf.skew u v, hskew u v]
    omega
  · -- capacity bound
    intro u v
    simp only [f']
    rcases hcap u v with hle0 | ⟨heq1, hres⟩
    · have hb := hf.cap_bound u v; omega
    · rw [heq1]
      simp [resAdj, resCap] at hres
      omega
  · -- flow conservation
    intro v hvs hvt
    simp only [f']
    rw [sumFin_add, hf.conserve v hvs hvt, hrow v]
    simp [hvs, hvt]
  · -- flow value increases by 1
    unfold flowValue
    simp only [f']
    rw [sumFin_add, hrow N.s]
    simp [N.s_ne_t]

/-! ### Theorem 3: Max-Flow Min-Cut Theorem -/

/-- A flow `f` is a maximum flow if no valid flow has strictly larger value. -/
def IsMaxFlow {n : Nat} (N : FlowNetwork n) (f : Flow n) : Prop :=
  IsValidFlow N f ∧ ∀ f' : Flow n, IsValidFlow N f' → flowValue N f' ≤ flowValue N f

/-- An `s`-`t` cut `S` is a minimum cut if no `s`-`t` cut has strictly smaller capacity. -/
def IsMinCut {n : Nat} (N : FlowNetwork n) (S : Fin n → Bool) : Prop :=
  IsSTCut N S ∧ ∀ S' : Fin n → Bool, IsSTCut N S' → cutCap N S ≤ cutCap N S'

/-- Theorem 3a (No-Augmenting-Path Optimality):
    If `f` is a valid flow and `t` is NOT reachable from `s` in the residual graph of `f`,
    then the residual-reachable set `S` is an `s`-`t` cut with `flowValue N f = cutCap N S`.
    Consequently, `f` is a maximum flow and `S` is a minimum `s`-`t` cut. -/
theorem no_augmenting_path_implies_max_flow_min_cut {n : Nat} (N : FlowNetwork n) (f : Flow n)
    (hf : IsValidFlow N f) (hno : ¬ ResReachable N f N.s N.t) :
    ∃ S : Fin n → Bool,
      IsSTCut N S ∧ flowValue N f = cutCap N S ∧ IsMaxFlow N f ∧ IsMinCut N S := by
  let S : Fin n → Bool := fun v => @decide (ResReachable N f N.s v) (Classical.propDecidable _)
  have hS_iff : ∀ v : Fin n, S v = true ↔ ResReachable N f N.s v := by
    intro v
    simp only [S, decide_eq_true_eq]
  have hS_cut : IsSTCut N S := by
    refine ⟨(hS_iff N.s).mpr (ResReachable.refl N.s), ?_⟩
    cases h : S N.t
    · rfl
    · exact absurd ((hS_iff N.t).mp h) hno
  have heq : flowValue N f = cutCap N S := by
    rw [flowValue_eq_netFlow N f S hf hS_cut]
    unfold netFlow cutCap
    apply sumFin_congr
    intro u
    cases hSu : S u
    · rfl
    · simp only [↓reduceIte]
      apply sumFin_congr
      intro v
      cases hSv : S v
      · simp only [Bool.not_false, ↓reduceIte]
        have hu_reach : ResReachable N f N.s u := (hS_iff u).mp hSu
        have hv_not : ¬ ResReachable N f N.s v := fun h => by
          have := (hS_iff v).mpr h; rw [hSv] at this; exact Bool.noConfusion this
        have hnot_res : resAdj N f u v = false := by
          cases hr : resAdj N f u v
          · rfl
          · exact absurd (ResReachable.step hu_reach hr) hv_not
        have hge : (N.cap u v : Int) ≤ f u v := by
          simp [resAdj, resCap] at hnot_res
          omega
        have hle := hf.cap_bound u v
        omega
      · rfl
  have hmax : IsMaxFlow N f :=
    ⟨hf, fun f' hf' => by rw [heq]; exact weak_duality N f' S hf' hS_cut⟩
  have hmin : IsMinCut N S :=
    ⟨hS_cut, fun S' hS' => by rw [← heq]; exact weak_duality N f S' hf hS'⟩
  exact ⟨S, hS_cut, heq, hmax, hmin⟩

/-- Theorem 3b (Max-Flow Min-Cut Existence Theorem, Ford–Fulkerson 1956):
    Every finite integer-capacity flow network admits a maximum integer flow `f` and
    a minimum `s`-`t` cut `S` such that `flowValue N f = cutCap N S`. -/
theorem max_flow_min_cut_existence {n : Nat} (N : FlowNetwork n) :
    ∃ (f : Flow n) (S : Fin n → Bool),
      IsMaxFlow N f ∧ IsMinCut N S ∧ flowValue N f = cutCap N S := by
  -- Use trivial cut S₀ = {s} as an upper bound on every valid flow value
  let S0 : Fin n → Bool := fun v => decide (v = N.s)
  have hS0 : IsSTCut N S0 := by
    refine ⟨by simp [S0], ?_⟩
    simp [S0, N.s_ne_t.symm]
  have hiter : ∀ (slack : Nat) (f : Flow n),
      IsValidFlow N f → cutCap N S0 - flowValue N f ≤ (slack : Int) →
      ∃ (f_opt : Flow n) (S : Fin n → Bool),
        IsMaxFlow N f_opt ∧ IsMinCut N S ∧ flowValue N f_opt = cutCap N S := by
    intro slack
    induction slack with
    | zero =>
      intro f hf hslack
      by_cases hreach : ResReachable N f N.s N.t
      · rcases augment_flow N f hf hreach with ⟨f', hf', hval'⟩
        have hwd := weak_duality N f' S0 hf' hS0
        omega
      · rcases no_augmenting_path_implies_max_flow_min_cut N f hf hreach with
          ⟨S, _, heq, hmax, hmin⟩
        exact ⟨f, S, hmax, hmin, heq⟩
    | succ slack ih =>
      intro f hf hslack
      by_cases hreach : ResReachable N f N.s N.t
      · rcases augment_flow N f hf hreach with ⟨f', hf', hval'⟩
        exact ih f' hf' (by omega)
      · rcases no_augmenting_path_implies_max_flow_min_cut N f hf hreach with
          ⟨S, _, heq, hmax, hmin⟩
        exact ⟨f, S, hmax, hmin, heq⟩
  have h0_le : 0 ≤ cutCap N S0 := by
    have hwd := weak_duality N zeroFlow S0 (isValidFlow_zero N) hS0
    rw [flowValue_zero] at hwd
    exact hwd
  exact hiter (cutCap N S0).toNat zeroFlow (isValidFlow_zero N) (by rw [flowValue_zero]; omega)

#print axioms flowValue_eq_netFlow
#print axioms weak_duality
#print axioms augment_flow
#print axioms no_augmenting_path_implies_max_flow_min_cut
#print axioms max_flow_min_cut_existence

end Algorithms.MaxFlowMinCut
