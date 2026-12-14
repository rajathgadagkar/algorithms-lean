/-!
# Information-Theoretic Ω(n log n) Lower Bound for Comparison Sorting

Formalization of the Ford–Johnson (1959) / Knuth (1973) decision-tree lower
bound for comparison-based sorting algorithms.

We prove:
1. **Binary Tree Leaf Bound** (`leaves_le_pow_depth`): every binary decision
   tree `t` satisfies `leaves t ≤ 2 ^ depth t`.
2. **Distinguishability Bound** (`distinguish_le_pow_depth`): any decision tree
   that produces pairwise distinct outputs on `m` inputs has `m ≤ 2 ^ depth t`.
3. **Factorial Permutation Enumeration** (`length_allPerms`, `nodup_allPerms`):
   there are `n!` pairwise distinct permutations of `{0, ..., n - 1}`.
4. **Comparison Sorting Lower Bound** (`comparison_sorting_lower_bound`):
   any valid comparison sorting decision tree for length-`n` arrays satisfies
   `n! ≤ 2 ^ depth t`.
5. **Stirling-Style Lower Bound** (`pow_half_le_factorial`,
   `comparison_sorting_lower_bound_stirling`):
   `(n / 2) ^ (n / 2) ≤ n! ≤ 2 ^ depth t`, establishing `depth t = Ω(n log n)`.
-/

namespace Algorithms.ComparisonSortingLowerBound

/-! ## 1. Binary Comparison Decision Trees -/

/-- A binary comparison decision tree with outputs of type `α`.
Internal nodes compare array positions `i` and `j` and branch on the boolean
outcome; leaves emit an output of type `α`. -/
inductive DecisionTree (α : Type) where
  | leaf (out : α) : DecisionTree α
  | branch (i j : Nat) (left right : DecisionTree α) : DecisionTree α

/-- Worst-case comparison depth (height) of a decision tree. -/
def depth {α : Type} : DecisionTree α → Nat
  | .leaf _ => 0
  | .branch _ _ l r => 1 + max (depth l) (depth r)

/-- Number of leaves in a decision tree. -/
def leaves {α : Type} : DecisionTree α → Nat
  | .leaf _ => 1
  | .branch _ _ l r => leaves l + leaves r

/-- Evaluate a decision tree against a binary comparison oracle `cmp`. -/
def eval {α : Type} : DecisionTree α → (Nat → Nat → Bool) → α
  | .leaf out, _ => out
  | .branch i j l r, cmp => if cmp i j then eval l cmp else eval r cmp

/-- List of all leaf outputs of a decision tree. -/
def leafOutputs {α : Type} : DecisionTree α → List α
  | .leaf out => [out]
  | .branch _ _ l r => leafOutputs l ++ leafOutputs r

theorem pow_two_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- **Binary Tree Leaf Bound**: a binary decision tree of depth `d` has at most
`2 ^ d` leaves. -/
theorem leaves_le_pow_depth {α : Type} : ∀ (t : DecisionTree α),
    leaves t ≤ 2 ^ depth t
  | .leaf _ => by simp [leaves, depth]
  | .branch _ _ l r => by
    simp only [leaves, depth]
    have hl := leaves_le_pow_depth l
    have hr := leaves_le_pow_depth r
    have h1 : 2 ^ depth l ≤ 2 ^ max (depth l) (depth r) :=
      pow_two_mono (Nat.le_max_left _ _)
    have h2 : 2 ^ depth r ≤ 2 ^ max (depth l) (depth r) :=
      pow_two_mono (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max (depth l) (depth r)) =
        2 ^ max (depth l) (depth r) + 2 ^ max (depth l) (depth r) := by
      rw [Nat.add_comm, Nat.pow_succ]
      omega
    omega

theorem length_leafOutputs {α : Type} : ∀ (t : DecisionTree α),
    (leafOutputs t).length = leaves t
  | .leaf _ => rfl
  | .branch _ _ l r => by
    simp [leafOutputs, leaves, length_leafOutputs l, length_leafOutputs r]

theorem eval_mem_leafOutputs {α : Type} (cmp : Nat → Nat → Bool) :
    ∀ (t : DecisionTree α), eval t cmp ∈ leafOutputs t
  | .leaf out => by simp [eval, leafOutputs]
  | .branch i j l r => by
    simp only [eval, leafOutputs, List.mem_append]
    split
    · exact Or.inl (eval_mem_leafOutputs cmp l)
    · exact Or.inr (eval_mem_leafOutputs cmp r)

/-! ## 2. Pigeonhole / Counting on Duplicate-Free Lists -/

/-- Inductive predicate asserting that all elements of a list are pairwise distinct. -/
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {x : α} {xs : List α} : x ∉ xs → Nodup xs → Nodup (x :: xs)

/-- Remove the first occurrence of `a` from a list. -/
def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
    unfold eraseFirst
    by_cases hya : y = a
    · simp [hya]
    · simp only [hya, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact absurd rfl hya
      | tail _ h' =>
        have ih := length_eraseFirst a h'
        omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ eraseFirst a ys
  | [], h => by cases h
  | y :: ys, h => by
    unfold eraseFirst
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      cases h with
      | head => exact absurd hya hne
      | tail _ h' => exact h'
    · simp only [hya, ↓reduceIte]
      cases h with
      | head => exact .head _
      | tail _ h' => exact .tail _ (mem_eraseFirst_of_ne hne h')

/-- **Pigeonhole Principle for lists**: if `xs` has no duplicates and every
element of `xs` occurs in `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, Nodup xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, ys, .cons ha_not_mem hnodup, hsub => by
    have ha_ys : a ∈ ys := hsub a (.head _)
    have hsub' : ∀ x ∈ as, x ∈ eraseFirst a ys := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_mem (h ▸ hx)
      exact mem_eraseFirst_of_ne hne (hsub x (.tail _ hx))
    have hrec := nodup_length_le_of_subset hnodup hsub'
    have hlen := length_eraseFirst a ha_ys
    simp only [List.length_cons]
    omega

theorem nodup_map {α β : Type} {f : α → β} :
    ∀ {xs : List α}, Nodup xs → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
    Nodup (xs.map f)
  | [], _, _ => .nil
  | x :: xs, .cons hx hnodup, hinj => by
    apply Nodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hxy : x = y := hinj x (.head _) y (.tail _ hy) hfy.symm
      exact hx (hxy ▸ hy)
    · exact nodup_map hnodup (fun a ha b hb hab => hinj a (.tail _ ha) b (.tail _ hb) hab)

/-- **Distinguishability Lower Bound**: any decision tree that produces pairwise
distinct outputs on a list `inputs` of comparison oracles satisfies
`inputs.length ≤ 2 ^ depth t`. -/
theorem distinguish_le_pow_depth {α : Type} [DecidableEq α]
    (t : DecisionTree α) (inputs : List (Nat → Nat → Bool))
    (hdistinct : Nodup (inputs.map (eval t))) :
    inputs.length ≤ 2 ^ depth t := by
  have hsub : ∀ out ∈ inputs.map (eval t), out ∈ leafOutputs t := by
    intro out hout
    rcases List.mem_map.mp hout with ⟨cmp, _, rfl⟩
    exact eval_mem_leafOutputs cmp t
  have h1 : (inputs.map (eval t)).length ≤ (leafOutputs t).length :=
    nodup_length_le_of_subset hdistinct hsub
  rw [List.length_map, length_leafOutputs] at h1
  exact Nat.le_trans h1 (leaves_le_pow_depth t)

/-! ## 3. Factorial and Enumeration of All n! Permutations -/

/-- Factorial `n!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_pos : ∀ n : Nat, 0 < factorial n
  | 0 => by simp [factorial]
  | n + 1 => by
    simp only [factorial]
    exact Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

theorem factorial_mono {a b : Nat} (h : a ≤ b) : factorial a ≤ factorial b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [factorial]
    calc
      factorial a ≤ factorial m := ih
      _ = 1 * factorial m := (Nat.one_mul _).symm
      _ ≤ (m + 1) * factorial m := Nat.mul_le_mul_right _ (by omega)

/-- Insert `x` at every position in a list `xs`, returning `xs.length + 1` lists. -/
def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- Enumerate all permutations of `{0, 1, ..., n - 1}`. -/
def allPerms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allPerms n).flatMap (insertAll n)

theorem length_insertAll (x : Nat) : ∀ (xs : List Nat),
    (insertAll x xs).length = xs.length + 1
  | [] => rfl
  | _ :: ys => by simp [insertAll, length_insertAll x ys]

theorem mem_insertAll_length {x : Nat} : ∀ {xs r : List Nat},
    r ∈ insertAll x xs → r.length = xs.length + 1
  | [], r, hr => by
    simp only [insertAll, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; rfl
  | y :: ys, r, hr => by
    simp only [insertAll, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · rfl
    · simp [mem_insertAll_length hr']

theorem mem_insertAll_bound {x n : Nat} (hxn : x < n) : ∀ {xs r : List Nat},
    (∀ a ∈ xs, a < n) → r ∈ insertAll x xs → ∀ a ∈ r, a < n
  | [], r, _, hr, a, ha => by
    simp only [insertAll, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    cases ha with
    | head => exact hxn
    | tail _ hnil => cases hnil
  | y :: ys, r, hbound, hr, a, ha => by
    simp only [insertAll, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · cases ha with
      | head => exact hxn
      | tail _ ha' => exact hbound a ha'
    · cases ha with
      | head => exact hbound y (.head _)
      | tail _ ha' =>
        exact mem_insertAll_bound hxn (fun b hb => hbound b (.tail _ hb)) hr' a ha'

theorem filter_ne_of_not_mem (x : Nat) : ∀ {xs : List Nat},
    x ∉ xs → xs.filter (fun z => z != x) = xs
  | [], _ => rfl
  | y :: ys, h => by
    have hne : y ≠ x := fun heq => h (heq ▸ .head _)
    have hnot : x ∉ ys := fun hmem => h (.tail _ hmem)
    have hbool : (y != x) = true := bne_iff_ne.mpr hne
    simp [List.filter, hbool, filter_ne_of_not_mem x hnot]

theorem filter_ne_mem_insertAll (x : Nat) : ∀ {xs r : List Nat},
    x ∉ xs → r ∈ insertAll x xs → r.filter (fun z => z != x) = xs
  | [], r, _, hr => by
    simp only [insertAll, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp [List.filter]
  | y :: ys, r, hnot, hr => by
    have hyne : y ≠ x := fun heq => hnot (heq ▸ .head _)
    have hnot_ys : x ∉ ys := fun hmem => hnot (.tail _ hmem)
    have hybool : (y != x) = true := bne_iff_ne.mpr hyne
    simp only [insertAll, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · simp only [List.filter, bne_self_eq_false, hybool]
      rw [filter_ne_of_not_mem x hnot_ys]
    · simp only [List.filter, hybool]
      rw [filter_ne_mem_insertAll x hnot_ys hr']

theorem nodup_insertAll (x : Nat) : ∀ {xs : List Nat},
    x ∉ xs → Nodup (insertAll x xs)
  | [], _ => .cons (by simp) .nil
  | y :: ys, hnot => by
    have hyne : y ≠ x := fun heq => hnot (heq ▸ .head _)
    have hnot_ys : x ∉ ys := fun hmem => hnot (.tail _ hmem)
    unfold insertAll
    apply Nodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨r', _, hr'⟩
      injection hr' with hxy
      exact hyne hxy
    · apply nodup_map (nodup_insertAll x hnot_ys)
      intro a _ b _ hab
      injection hab

theorem nodup_append {α : Type} : ∀ {xs ys : List α},
    Nodup xs → Nodup ys → (∀ a ∈ xs, a ∉ ys) → Nodup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, .cons hx hxs, hys, hdisj => by
    simp only [List.cons_append]
    apply Nodup.cons
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hx h1
      · exact hdisj x (.head _) h2
    · exact nodup_append hxs hys (fun a ha => hdisj a (.tail _ ha))

theorem nodup_flatMap {α β : Type} {f : α → List β} : ∀ {xs : List α},
    Nodup xs →
    (∀ x ∈ xs, Nodup (f x)) →
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ f x, b ∉ f y) →
    Nodup (xs.flatMap f)
  | [], _, _, _ => .nil
  | x :: xs, .cons hx hxs, hnodup, hdisj => by
    simp only [List.flatMap_cons]
    apply nodup_append (hnodup x (.head _))
    · exact nodup_flatMap hxs
        (fun a ha => hnodup a (.tail _ ha))
        (fun a ha b hb hne => hdisj a (.tail _ ha) b (.tail _ hb) hne)
    · intro b hb hmem
      rcases List.mem_flatMap.mp hmem with ⟨y, hy, hby⟩
      have hne : x ≠ y := fun heq => hx (heq ▸ hy)
      exact hdisj x (.head _) y (.tail _ hy) hne b hb hby

theorem length_flatMap_const {α β : Type} {f : α → List β} {k : Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length = k) →
    (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (.head _), length_flatMap_const (fun y hy => h y (.tail _ hy))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem allPerms_length_elem : ∀ (n : Nat) (p : List Nat),
    p ∈ allPerms n → p.length = n
  | 0, p, hp => by
    simp only [allPerms, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rfl
  | n + 1, p, hp => by
    simp only [allPerms, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, hpq⟩
    rw [mem_insertAll_length hpq, allPerms_length_elem n q hq]

theorem allPerms_bound : ∀ (n : Nat) (p : List Nat),
    p ∈ allPerms n → ∀ a ∈ p, a < n
  | 0, p, hp, a, ha => by
    simp only [allPerms, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; cases ha
  | n + 1, p, hp, a, ha => by
    simp only [allPerms, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, hpq⟩
    have hqb : ∀ b ∈ q, b < n + 1 := fun b hb =>
      Nat.lt_succ_of_lt (allPerms_bound n q hq b hb)
    exact mem_insertAll_bound (Nat.lt_succ_self n) hqb hpq a ha

/-- **Cardinality of `allPerms n`**: there are exactly `n!` permutations. -/
theorem length_allPerms : ∀ (n : Nat), (allPerms n).length = factorial n
  | 0 => rfl
  | n + 1 => by
    unfold allPerms
    rw [length_flatMap_const (k := n + 1)]
    · rw [length_allPerms n, factorial, Nat.mul_comm]
    · intro p hp
      rw [length_insertAll, allPerms_length_elem n p hp]

/-- **Distinctness of `allPerms n`**: all `n!` enumerated permutations are
pairwise distinct. -/
theorem nodup_allPerms : ∀ (n : Nat), Nodup (allPerms n)
  | 0 => .cons (by simp) .nil
  | n + 1 => by
    unfold allPerms
    apply nodup_flatMap (nodup_allPerms n)
    · intro p hp
      have hnot : n ∉ p := fun hmem => Nat.lt_irrefl n (allPerms_bound n p hp n hmem)
      exact nodup_insertAll n hnot
    · intro p hp q hq hne r hrp hrq
      have hnotp : n ∉ p := fun hmem => Nat.lt_irrefl n (allPerms_bound n p hp n hmem)
      have hnotq : n ∉ q := fun hmem => Nat.lt_irrefl n (allPerms_bound n q hq n hmem)
      have hfp := filter_ne_mem_insertAll n hnotp hrp
      have hfq := filter_ne_mem_insertAll n hnotq hrq
      exact hne (hfp.symm.trans hfq)

/-! ## 4. Comparison Sorting Lower Bound (`n! ≤ 2 ^ depth t`) -/

/-- Comparison oracle induced by an input array `p : List Nat`:
compares `p[i] ≤ p[j]` (defaulting to `0` out of bounds). -/
def cmpOfList (p : List Nat) (i j : Nat) : Bool :=
  decide (p.getD i 0 ≤ p.getD j 0)

/-- A decision tree `t : DecisionTree (List Nat)` is a **valid comparison sorter**
for length-`n` arrays if, for every permutation `p ∈ allPerms n`, evaluating `t`
on `cmpOfList p` outputs a list `π` of `n` valid indices (`< n`) such that
indexing `p` by `π` yields the sorted sequence `[0, 1, ..., n - 1]`. -/
def ValidSorter (n : Nat) (t : DecisionTree (List Nat)) : Prop :=
  ∀ p ∈ allPerms n,
    let π := eval t (cmpOfList p)
    π.length = n ∧ (∀ k ∈ π, k < n) ∧ π.map (fun k => p.getD k 0) = List.range n

theorem nodup_range : ∀ (n : Nat), Nodup (List.range n)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ]
    apply nodup_append (nodup_range n) (.cons (by simp) .nil)
    intro a ha hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    have hlt := List.mem_range.mp ha
    omega

theorem nodup_of_nodup_map {α β : Type} {f : α → β} : ∀ {xs : List α},
    Nodup (xs.map f) → Nodup xs
  | [], _ => .nil
  | x :: xs, .cons hfx hrest => by
    apply Nodup.cons
    · intro hx
      exact hfx (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · exact nodup_of_nodup_map hrest

theorem mem_of_nodup_length_eq_range {π : List Nat} {n : Nat}
    (hnodup : Nodup π) (hlen : π.length = n) (hbound : ∀ k ∈ π, k < n) :
    ∀ j < n, j ∈ π := by
  intro j hj
  by_cases hmem : j ∈ π
  · exact hmem
  · have hnodup' : Nodup (j :: π) := .cons hmem hnodup
    have hsub : ∀ x ∈ j :: π, x ∈ List.range n := by
      intro x hx
      cases hx with
      | head => exact List.mem_range.mpr hj
      | tail _ hx' => exact List.mem_range.mpr (hbound x hx')
    have hle := nodup_length_le_of_subset hnodup' hsub
    simp only [List.length_cons, List.length_range, hlen] at hle
    omega

theorem list_eq_of_getD_eq : ∀ {p q : List Nat},
    p.length = q.length → (∀ j < p.length, p.getD j 0 = q.getD j 0) → p = q
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hget => by
    have hab : a = b := hget 0 (by simp)
    subst hab
    have htail : as = bs := list_eq_of_getD_eq (by simp at hlen; exact hlen) (by
      intro j hj
      exact hget (j + 1) (by simp; omega))
    rw [htail]

theorem map_eq_implies_eq_on_mem {α β : Type} {f g : α → β} : ∀ {xs : List α},
    xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, h => by cases h
  | y :: ys, heq, x, hx => by
    simp only [List.map_cons] at heq
    injection heq with hhead htail
    cases hx with
    | head => exact hhead
    | tail _ hx' => exact map_eq_implies_eq_on_mem htail x hx'

/-- Any valid comparison sorter must map distinct input permutations to distinct
leaf outputs. -/
theorem validSorter_inj {n : Nat} {t : DecisionTree (List Nat)}
    (hvalid : ValidSorter n t) :
    ∀ p ∈ allPerms n, ∀ q ∈ allPerms n,
      eval t (cmpOfList p) = eval t (cmpOfList q) → p = q := by
  intro p hp q hq heval
  obtain ⟨hplen, hpbound, hpmap⟩ := hvalid p hp
  obtain ⟨_, _, hqmap⟩ := hvalid q hq
  rw [← heval] at hqmap
  let π := eval t (cmpOfList p)
  have hnodup_map : Nodup (π.map (fun k => p.getD k 0)) := by
    rw [hpmap]; exact nodup_range n
  have hnodup_π : Nodup π := nodup_of_nodup_map hnodup_map
  have hmem_all : ∀ j < n, j ∈ π := mem_of_nodup_length_eq_range hnodup_π hplen hpbound
  have hmap_eq : π.map (fun k => p.getD k 0) = π.map (fun k => q.getD k 0) :=
    hpmap.trans hqmap.symm
  have hlen_p : p.length = n := allPerms_length_elem n p hp
  have hlen_q : q.length = n := allPerms_length_elem n q hq
  apply list_eq_of_getD_eq (hlen_p.trans hlen_q.symm)
  intro j hj
  rw [hlen_p] at hj
  exact map_eq_implies_eq_on_mem hmap_eq j (hmem_all j hj)

/-- **Comparison Sorting Lower Bound (Factorial Form)**:
any valid comparison sorting decision tree for `n` elements has depth `d`
satisfying `n! ≤ 2 ^ d`. -/
theorem comparison_sorting_lower_bound {n : Nat} {t : DecisionTree (List Nat)}
    (hvalid : ValidSorter n t) :
    factorial n ≤ 2 ^ depth t := by
  have hnodup_out : Nodup ((allPerms n).map (fun p => eval t (cmpOfList p))) :=
    nodup_map (nodup_allPerms n) (validSorter_inj hvalid)
  have hmap_eq : (allPerms n).map (fun p => eval t (cmpOfList p)) =
      ((allPerms n).map cmpOfList).map (eval t) := by
    rw [List.map_map]; rfl
  rw [hmap_eq] at hnodup_out
  have hbound := distinguish_le_pow_depth t ((allPerms n).map cmpOfList) hnodup_out
  rw [List.length_map, length_allPerms] at hbound
  exact hbound

/-! ## 5. Stirling-Style Lower Bound: (n/2)^(n/2) ≤ n! ≤ 2^d -/

/-- Helper: `a! * a^b ≤ (a + b)!` for all natural numbers `a, b`. -/
theorem factorial_mul_pow_le (a : Nat) : ∀ (b : Nat),
    factorial a * a ^ b ≤ factorial (a + b)
  | 0 => by simp
  | b + 1 => by
    have ih := factorial_mul_pow_le a b
    have hstep : factorial (a + (b + 1)) = (a + b + 1) * factorial (a + b) := by
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this, factorial]
    rw [hstep, Nat.pow_succ, ← Nat.mul_assoc]
    calc
      factorial a * a ^ b * a ≤ factorial (a + b) * a := Nat.mul_le_mul_right a ih
      _ = a * factorial (a + b) := Nat.mul_comm _ _
      _ ≤ (a + b + 1) * factorial (a + b) := Nat.mul_le_mul_right _ (by omega)

/-- **Stirling-Style Factorial Lower Bound**: `(n / 2) ^ (n / 2) ≤ n!` for all `n`. -/
theorem pow_half_le_factorial (n : Nat) : (n / 2) ^ (n / 2) ≤ factorial n := by
  let k := n / 2
  have h1 : 1 ≤ factorial k := factorial_pos k
  have h2 : k ^ k ≤ factorial k * k ^ k := by
    calc
      k ^ k = 1 * k ^ k := (Nat.one_mul _).symm
      _ ≤ factorial k * k ^ k := Nat.mul_le_mul_right _ h1
  have h3 : factorial k * k ^ k ≤ factorial (k + k) := factorial_mul_pow_le k k
  have h4 : factorial (k + k) ≤ factorial n := factorial_mono (by omega)
  exact Nat.le_trans h2 (Nat.le_trans h3 h4)

/-- **Information-Theoretic Ω(n log n) Lower Bound**:
for every valid comparison sorting decision tree `t` on `n` elements,
`(n / 2) ^ (n / 2) ≤ 2 ^ depth t`, whence `depth t ≥ (n / 2) * log₂ (n / 2)`. -/
theorem comparison_sorting_lower_bound_stirling {n : Nat} {t : DecisionTree (List Nat)}
    (hvalid : ValidSorter n t) :
    (n / 2) ^ (n / 2) ≤ 2 ^ depth t :=
  Nat.le_trans (pow_half_le_factorial n) (comparison_sorting_lower_bound hvalid)

#print axioms leaves_le_pow_depth
#print axioms distinguish_le_pow_depth
#print axioms length_allPerms
#print axioms nodup_allPerms
#print axioms comparison_sorting_lower_bound
#print axioms pow_half_le_factorial
#print axioms comparison_sorting_lower_bound_stirling

end Algorithms.ComparisonSortingLowerBound
