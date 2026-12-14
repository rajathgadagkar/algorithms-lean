/-
  Rado–Edmonds Matroid Greedy Theorem (Rado 1957, Edmonds 1971)
  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.MatroidGreedyTheorem

/-! ### Part 1: Finite Sets on `Fin n` and Matroid Axioms -/

/-- A subset of `Fin n` represented by its Boolean characteristic function. -/
abbrev FinSet (n : Nat) := Fin n → Bool

/-- The empty subset of `Fin n`. -/
def emptySet {n : Nat} : FinSet n := fun _ => false

/-- Subset inclusion `A ⊆ B`. -/
def Subset {n : Nat} (A B : FinSet n) : Prop :=
  ∀ e : Fin n, A e = true → B e = true

/-- Insert an element `e` into a subset `S`. -/
def addElem {n : Nat} (e : Fin n) (S : FinSet n) : FinSet n :=
  fun x => if x == e then true else S x

/-- Intersection of a subset `S` with the elements listed in `L`. -/
def restrict {n : Nat} (S : FinSet n) (L : List (Fin n)) : FinSet n :=
  fun x => S x && L.contains x

/-- Cardinality of a subset `S` of `Fin n`. -/
def card {n : Nat} (S : FinSet n) : Nat :=
  ((List.finRange n).filter S).length

/-- Count of elements in `L` that belong to `S`. -/
def countOn {n : Nat} (S : FinSet n) : List (Fin n) → Nat
  | [] => 0
  | e :: rest => (if S e then 1 else 0) + countOn S rest

/-- Sum of weights of elements in `L` that belong to `S`. -/
def weightOn {n : Nat} (w : Fin n → Nat) (S : FinSet n) : List (Fin n) → Nat
  | [] => 0
  | e :: rest => (if S e then w e else 0) + weightOn w S rest

/-- Total weight of a subset `S` of `Fin n`. -/
def totalWeight {n : Nat} (w : Fin n → Nat) (S : FinSet n) : Nat :=
  weightOn w S (List.finRange n)

/-- A finite matroid `(Fin n, indep)` given by an independence oracle satisfying:
    1. Non-emptiness (`∅` is independent),
    2. Hereditary property (subsets of independent sets are independent),
    3. Augmentation / Exchange property (`|A| < |B| → ∃ e ∈ B \ A, A ∪ {e}` independent). -/
structure Matroid (n : Nat) where
  indep : FinSet n → Bool
  empty_indep : indep emptySet = true
  hereditary : ∀ A B : FinSet n, Subset A B → indep B = true → indep A = true
  augment : ∀ A B : FinSet n,
    indep A = true → indep B = true → card A < card B →
    ∃ e : Fin n, B e = true ∧ A e = false ∧ indep (addElem e A) = true

/-! ### Part 2: Sorting `Fin n` in Non-Increasing Weight Order -/

/-- A list of elements is sorted in non-increasing order of weight `w`. -/
inductive SortedDesc {n : Nat} (w : Fin n → Nat) : List (Fin n) → Prop where
  | nil : SortedDesc w []
  | single (a : Fin n) : SortedDesc w [a]
  | cons {a b : Fin n} {xs : List (Fin n)} :
      w b ≤ w a → SortedDesc w (b :: xs) → SortedDesc w (a :: b :: xs)

/-- Insert `x` into a weight-descending list. -/
def insertDesc {n : Nat} (w : Fin n → Nat) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if w y ≤ w x then x :: y :: ys else y :: insertDesc w x ys

/-- Insertion sort in non-increasing order of weight `w`. -/
def sortDesc {n : Nat} (w : Fin n → Nat) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertDesc w x (sortDesc w xs)

theorem sortedDesc_tail {n : Nat} {w : Fin n → Nat} {a : Fin n} {xs : List (Fin n)}
    (h : SortedDesc w (a :: xs)) : SortedDesc w xs := by
  cases h with
  | single _ => exact SortedDesc.nil
  | cons _ hs => exact hs

theorem sortedDesc_head_ge {n : Nat} {w : Fin n → Nat} {a : Fin n} {xs : List (Fin n)}
    (h : SortedDesc w (a :: xs)) : ∀ x ∈ xs, w x ≤ w a := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy => exact Nat.le_trans (ih hby x hxy) hab

theorem insertDesc_mem {n : Nat} (w : Fin n → Nat) (x y : Fin n) (xs : List (Fin n)) :
    y ∈ insertDesc w x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem length_insertDesc {n : Nat} (w : Fin n → Nat) (x : Fin n) (xs : List (Fin n)) :
    (insertDesc w x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [insertDesc]
    split <;> simp [ih]

theorem insertDesc_sorted {n : Nat} (w : Fin n → Nat) (x : Fin n) {xs : List (Fin n)}
    (hs : SortedDesc w xs) : SortedDesc w (insertDesc w x xs) := by
  induction xs with
  | nil => exact SortedDesc.single x
  | cons a as ih =>
    simp only [insertDesc]
    split
    · exact SortedDesc.cons ‹w a ≤ w x› hs
    · have hgt : w x ≤ w a := Nat.le_of_lt (Nat.gt_of_not_le ‹¬ w a ≤ w x›)
      have htail := ih (sortedDesc_tail hs)
      cases hres : insertDesc w x as with
      | nil =>
        have := length_insertDesc w x as
        rw [hres] at this; simp at this
      | cons b bs =>
        have hb : b ∈ insertDesc w x as := by rw [hres]; exact List.Mem.head bs
        rw [insertDesc_mem] at hb
        have hab : w b ≤ w a := by
          cases hb with
          | inl hbx => rw [hbx]; exact hgt
          | inr hbas => exact sortedDesc_head_ge hs b hbas
        rw [hres] at htail
        exact SortedDesc.cons hab htail

theorem sortDesc_sorted {n : Nat} (w : Fin n → Nat) (xs : List (Fin n)) :
    SortedDesc w (sortDesc w xs) := by
  induction xs with
  | nil => exact SortedDesc.nil
  | cons a as ih => exact insertDesc_sorted w a ih

theorem mem_sortDesc {n : Nat} (w : Fin n → Nat) {x : Fin n} {xs : List (Fin n)} :
    x ∈ sortDesc w xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortDesc]
  | cons a as ih => simp [sortDesc, insertDesc_mem, ih]

theorem insertDesc_nodup {n : Nat} (w : Fin n → Nat) {x : Fin n} {xs : List (Fin n)}
    (hx : x ∉ xs) (hnd : xs.Nodup) : (insertDesc w x xs).Nodup := by
  induction xs with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc]
    have hxa : x ≠ a := fun h => hx (h ▸ List.Mem.head as)
    have hxas : x ∉ as := fun h => hx (List.Mem.tail a h)
    have hnd_a : a ∉ as := (List.nodup_cons.mp hnd).1
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
    split
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih hxas hnd_as⟩
      rw [insertDesc_mem]
      rintro (h1 | h2)
      · exact hxa h1.symm
      · exact hnd_a h2

theorem sortDesc_nodup {n : Nat} (w : Fin n → Nat) {xs : List (Fin n)} (hnd : xs.Nodup) :
    (sortDesc w xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    apply insertDesc_nodup w _ (ih has)
    rw [mem_sortDesc]
    exact ha

theorem weightOn_insertDesc {n : Nat} (w : Fin n → Nat) (S : FinSet n) (x : Fin n)
    (xs : List (Fin n)) :
    weightOn w S (insertDesc w x xs) = (if S x then w x else 0) + weightOn w S xs := by
  induction xs with
  | nil => simp [insertDesc, weightOn]
  | cons a as ih =>
    simp only [insertDesc]
    split
    · simp [weightOn]
    · simp [weightOn, ih]
      omega

theorem weightOn_sortDesc {n : Nat} (w : Fin n → Nat) (S : FinSet n) (xs : List (Fin n)) :
    weightOn w S (sortDesc w xs) = weightOn w S xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sortDesc, weightOn_insertDesc, weightOn, ih]

/-! ### Part 3: The Matroid Greedy Algorithm -/

/-- Process elements in order, adding `e` to `S` iff `S ∪ {e}` remains independent. -/
def greedyPass {n : Nat} (M : Matroid n) : List (Fin n) → FinSet n → FinSet n
  | [], S => S
  | e :: rest, S =>
    if M.indep (addElem e S) then
      greedyPass M rest (addElem e S)
    else
      greedyPass M rest S

/-- **Rado–Edmonds Greedy Algorithm**:
    Sort `Fin n` in non-increasing weight order and greedily build an independent set. -/
def greedy {n : Nat} (M : Matroid n) (w : Fin n → Nat) : FinSet n :=
  greedyPass M (sortDesc w (List.finRange n)) emptySet

/-! ### Part 4: Basic Set & `greedyPass` Invariants -/

theorem subset_refl {n : Nat} (S : FinSet n) : Subset S S := fun _ h => h

theorem subset_trans {n : Nat} {A B C : FinSet n} (h1 : Subset A B) (h2 : Subset B C) :
    Subset A C := fun e he => h2 e (h1 e he)

theorem subset_addElem {n : Nat} (e : Fin n) (S : FinSet n) : Subset S (addElem e S) := by
  intro x hx
  simp only [addElem]
  split <;> simp [hx]

theorem addElem_mono {n : Nat} (e : Fin n) {A B : FinSet n} (h : Subset A B) :
    Subset (addElem e A) (addElem e B) := by
  intro x hx
  simp only [addElem] at hx ⊢
  split at hx
  · rename_i heq
    simp [heq]
  · rename_i hne
    simp [hne, h x hx]

theorem addElem_self {n : Nat} (e : Fin n) (S : FinSet n) : addElem e S e = true := by
  simp [addElem]

theorem addElem_ne {n : Nat} {e x : Fin n} (S : FinSet n) (hne : x ≠ e) :
    addElem e S x = S x := by
  have hbeq : (x == e) = false := beq_false_of_ne hne
  simp [addElem, hbeq]

theorem greedyPass_subset {n : Nat} (M : Matroid n) (L : List (Fin n)) (S : FinSet n) :
    Subset S (greedyPass M L S) := by
  induction L generalizing S with
  | nil => exact subset_refl S
  | cons e rest ih =>
    simp only [greedyPass]
    split
    · exact subset_trans (subset_addElem e S) (ih (addElem e S))
    · exact ih S

theorem greedyPass_indep {n : Nat} (M : Matroid n) (L : List (Fin n)) (S : FinSet n)
    (hS : M.indep S = true) : M.indep (greedyPass M L S) = true := by
  induction L generalizing S with
  | nil => exact hS
  | cons e rest ih =>
    simp only [greedyPass]
    split
    · rename_i hind
      exact ih (addElem e S) hind
    · exact ih S hS

/-- Elements not in `L` are untouched by `greedyPass M L S`. -/
theorem greedyPass_not_mem {n : Nat} (M : Matroid n) (L : List (Fin n)) (S : FinSet n)
    {x : Fin n} (hx : x ∉ L) : greedyPass M L S x = S x := by
  induction L generalizing S with
  | nil => rfl
  | cons e rest ih =>
    have hxe : x ≠ e := fun h => hx (h ▸ List.Mem.head rest)
    have hxr : x ∉ rest := fun h => hx (List.Mem.tail e h)
    simp only [greedyPass]
    split
    · rw [ih (addElem e S) hxr, addElem_ne S hxe]
    · exact ih S hxr

/-- If `e ∈ L` is not in `greedyPass M L S`, then adding `e` to `greedyPass M L S` is dependent. -/
theorem greedyPass_maximal_on {n : Nat} (M : Matroid n) (L : List (Fin n)) (S : FinSet n) :
    ∀ e ∈ L, greedyPass M L S e = false → M.indep (addElem e (greedyPass M L S)) = false := by
  induction L generalizing S with
  | nil => intro e he; cases he
  | cons a rest ih =>
    intro e he hfalse
    simp only [greedyPass] at hfalse ⊢
    cases he with
    | head =>
      split at hfalse
      · -- `a` was added, so `a ∈ greedyPass M rest (addElem a S)`, contradicting `hfalse`!
        have htrue : greedyPass M rest (addElem a S) a = true :=
          greedyPass_subset M rest (addElem a S) a (addElem_self a S)
        rw [htrue] at hfalse
        cases hfalse
      · rename_i hdep
        split
        · rename_i hcontr; exact absurd hcontr hdep
        · cases hres : M.indep (addElem a (greedyPass M rest S)) with
          | false => rfl
          | true =>
            have hsub : Subset (addElem a S) (addElem a (greedyPass M rest S)) :=
              addElem_mono a (greedyPass_subset M rest S)
            have htrue : M.indep (addElem a S) = true := M.hereditary _ _ hsub hres
            exact absurd htrue hdep
    | tail _ hrest =>
      split at hfalse
      · rename_i hind
        simp only [hind, ↓reduceIte]
        exact ih (addElem a S) e hrest hfalse
      · rename_i hdep
        simp only [hdep]
        exact ih S e hrest hfalse

theorem greedyPass_append {n : Nat} (M : Matroid n) (L1 L2 : List (Fin n)) (S : FinSet n) :
    greedyPass M (L1 ++ L2) S = greedyPass M L2 (greedyPass M L1 S) := by
  induction L1 generalizing S with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, greedyPass]
    split <;> exact ih _

/-! ### Part 5: Relating `card` and `countOn` on Prefix Lists -/

theorem countOn_append {n : Nat} (S : FinSet n) (L1 L2 : List (Fin n)) :
    countOn S (L1 ++ L2) = countOn S L1 + countOn S L2 := by
  induction L1 with
  | nil => simp [countOn]
  | cons a as ih => simp [countOn, ih]; omega

theorem weightOn_append {n : Nat} (w : Fin n → Nat) (S : FinSet n) (L1 L2 : List (Fin n)) :
    weightOn w S (L1 ++ L2) = weightOn w S L1 + weightOn w S L2 := by
  induction L1 with
  | nil => simp [weightOn]
  | cons a as ih => simp [weightOn, ih]; omega

theorem countOn_eq_filter_length {n : Nat} (S : FinSet n) (L : List (Fin n)) :
    countOn S L = (L.filter S).length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [countOn, List.filter_cons, ih]
    cases S a <;> simp <;> omega

theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.filter_cons]
    cases p a with
    | false => exact ih has
    | true =>
      apply List.nodup_cons.mpr
      exact ⟨fun h => ha (List.mem_filter.mp h).1, ih has⟩

theorem card_eq_countOn_nodup {n : Nat} (S : FinSet n) (L : List (Fin n))
    (hnd : L.Nodup) (hfull : ∀ e : Fin n, e ∈ L) :
    card S = countOn S L := by
  rw [countOn_eq_filter_length]
  have hnd1 : ((List.finRange n).filter S).Nodup :=
    nodup_filter S (List.nodup_finRange n)
  have hnd2 : (L.filter S).Nodup := nodup_filter S hnd
  have hmem : ∀ x, x ∈ (List.finRange n).filter S ↔ x ∈ L.filter S := by
    intro x
    simp [List.mem_filter, List.mem_finRange, hfull x]
  have hlen_eq : ∀ {α : Type} [DecidableEq α] (xs ys : List α),
      xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.length = ys.length := by
    intro α _ xs
    induction xs with
    | nil =>
      intro ys _ _ h
      cases ys with
      | nil => rfl
      | cons y _ =>
        have := (h y).mpr (List.Mem.head _)
        cases this
    | cons a as ih =>
      intro ys hnda hndy h
      have ha_as : a ∉ as := (List.nodup_cons.mp hnda).1
      have hnd_as : as.Nodup := (List.nodup_cons.mp hnda).2
      have ha_ys : a ∈ ys := (h a).mp (List.Mem.head as)
      let ys' := ys.erase a
      have hnd_ys' : ys'.Nodup := List.Nodup.erase a hndy
      have hmem' : ∀ x, x ∈ as ↔ x ∈ ys' := by
        intro x
        constructor
        · intro hx
          have hxa : x ≠ a := fun heq => ha_as (heq ▸ hx)
          exact (List.mem_erase_of_ne hxa).mpr ((h x).mp (List.Mem.tail a hx))
        · intro hx
          have hxa : x ≠ a := by
            intro heq; subst heq
            exact (List.Nodup.not_mem_erase hndy) hx
          have hxys : x ∈ ys := List.mem_of_mem_erase hx
          have hxa_as := (h x).mpr hxys
          cases hxa_as with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
      have hlen_sub := ih ys' hnd_as hnd_ys' hmem'
      have hlen_erase : ys'.length + 1 = ys.length := by
        have h1 : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha_ys
        have hpos : 0 < ys.length := List.length_pos_of_mem ha_ys
        dsimp only [ys']
        omega
      simp only [List.length_cons, hlen_sub, hlen_erase]
  exact hlen_eq _ _ hnd1 hnd2 hmem

theorem card_restrict_eq_countOn {n : Nat} (S : FinSet n) (L : List (Fin n)) (P : List (Fin n))
    (hnd : L.Nodup) (hfull : ∀ e : Fin n, e ∈ L)
    (hsplit : ∃ R : List (Fin n), L = P ++ R) :
    card (restrict S P) = countOn S P := by
  obtain ⟨R, rfl⟩ := hsplit
  rw [card_eq_countOn_nodup (restrict S P) (P ++ R) hnd hfull, countOn_append]
  have hP : countOn (restrict S P) P = countOn S P := by
    have hgen : ∀ (Q : List (Fin n)), (∀ x ∈ Q, x ∈ P) → countOn (restrict S P) Q = countOn S Q := by
      intro Q hsub
      induction Q with
      | nil => rfl
      | cons a as ih =>
        have ha : a ∈ P := hsub a (List.Mem.head as)
        simp [countOn, restrict, ha, ih (fun x hx => hsub x (List.Mem.tail a hx))]
    exact hgen P (fun _ h => h)
  have hR : countOn (restrict S P) R = 0 := by
    have hdisj : ∀ x ∈ R, x ∉ P := by
      intro x hxR hxP
      have hnd_app := List.nodup_append.mp hnd
      exact hnd_app.2.2 x hxP x hxR rfl
    have hgen : ∀ (Q : List (Fin n)), (∀ x ∈ Q, x ∉ P) → countOn (restrict S P) Q = 0 := by
      intro Q hdisjQ
      induction Q with
      | nil => rfl
      | cons a as ih =>
        have ha : a ∉ P := hdisjQ a (List.Mem.head as)
        simp [countOn, restrict, ha, ih (fun x hx => hdisjQ x (List.Mem.tail a hx))]
    exact hgen R hdisj
  omega

/-! ### Part 6: Prefix Rank Dominance Lemma & Abel Summation -/

/-- **Prefix Rank Dominance Lemma**:
    For any independent set `I`, let `L` be a duplicate-free enumeration of `Fin n`,
    and let `P = L.take k` be any prefix. Then `countOn I P ≤ countOn (greedyPass M L emptySet) P`. -/
theorem greedy_prefix_dominance {n : Nat} (M : Matroid n) (L : List (Fin n))
    (hnd : L.Nodup) (hfull : ∀ e : Fin n, e ∈ L)
    (I : FinSet n) (hI : M.indep I = true) (k : Nat) :
    countOn I (L.take k) ≤ countOn (greedyPass M L emptySet) (L.take k) := by
  let P := L.take k
  let R := L.drop k
  have hL : L = P ++ R := (List.take_append_drop k L).symm
  let GP := greedyPass M P emptySet
  let G := greedyPass M L emptySet
  -- On `P`, `G` agrees with `GP` (since `P` and `R` are disjoint and `greedyPass M R GP` only modifies `R`)!
  have hG_eq_GP : ∀ e ∈ P, G e = GP e := by
    intro e heP
    have heR : e ∉ R := by
      intro heR
      have hnd_app := List.nodup_append.mp (hL ▸ hnd)
      exact hnd_app.2.2 e heP e heR rfl
    show greedyPass M L emptySet e = GP e
    rw [hL, greedyPass_append]
    exact greedyPass_not_mem M R GP heR
  -- Therefore `countOn G P = countOn GP P`.
  have hcnt_G_GP : countOn G P = countOn GP P := by
    have hgen : ∀ (Q : List (Fin n)), (∀ e ∈ Q, G e = GP e) → countOn G Q = countOn GP Q := by
      intro Q hQ
      induction Q with
      | nil => rfl
      | cons a as ih =>
        simp [countOn, hQ a (List.Mem.head as), ih (fun e he => hQ e (List.Mem.tail a he))]
    exact hgen P hG_eq_GP
  -- Also `GP` is zero outside `P`, so `restrict GP P = GP`!
  have hGP_restr : ∀ x, restrict GP P x = GP x := by
    intro x
    by_cases hx : x ∈ P
    · simp [restrict, hx]
    · have hGPx : GP x = false := greedyPass_not_mem M P emptySet hx
      simp [restrict, hGPx]
  have hcard_GP : card GP = countOn GP P := by
    have h1 := card_restrict_eq_countOn GP L P hnd hfull ⟨R, hL⟩
    have heq : restrict GP P = GP := funext hGP_restr
    rw [heq] at h1
    exact h1
  have hcard_IP : card (restrict I P) = countOn I P :=
    card_restrict_eq_countOn I L P hnd hfull ⟨R, hL⟩
  -- Both `GP` and `restrict I P` are independent!
  have hGP_indep : M.indep GP = true := greedyPass_indep M P emptySet M.empty_indep
  have hIP_indep : M.indep (restrict I P) = true := by
    apply M.hereditary (restrict I P) I _ hI
    intro e he
    simp only [restrict, Bool.and_eq_true] at he
    exact he.1
  -- Now prove `card (restrict I P) ≤ card GP` by contradiction via `M.augment`!
  have hle : card (restrict I P) ≤ card GP := by
    by_cases hlt : card GP < card (restrict I P)
    · exfalso
      obtain ⟨e, heIP, heGP, hind⟩ := M.augment GP (restrict I P) hGP_indep hIP_indep hlt
      simp only [restrict, Bool.and_eq_true] at heIP
      have heP : e ∈ P := List.contains_iff_mem.mp heIP.2
      have hdep : M.indep (addElem e GP) = false :=
        greedyPass_maximal_on M P emptySet e heP heGP
      rw [hdep] at hind
      cases hind
    · omega
  rw [hcnt_G_GP, ← hcard_GP, ← hcard_IP]
  exact hle

/-- **Abel Summation / Majorization Lemma**:
    If `L` is sorted in non-increasing order of `w` and `countOn I (L.take k) ≤ countOn G (L.take k)`
    for every `k ≤ L.length`, then `weightOn w I L ≤ weightOn w G L`. -/
theorem abel_summation {n : Nat} (m : Nat) :
    ∀ (w : Fin n → Nat) (L : List (Fin n)) (I G : FinSet n),
      L.length ≤ m →
      SortedDesc w L →
      (∀ k, k ≤ L.length → countOn I (L.take k) ≤ countOn G (L.take k)) →
      weightOn w I L ≤ weightOn w G L := by
  induction m with
  | zero =>
    intro w L I G hlen _ _
    cases L with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | succ m' ih =>
    intro w L I G hlen hsort hpref
    cases hrev : L.reverse with
    | nil =>
      have hLnil : L = [] := List.reverse_eq_nil_iff.mp hrev
      subst hLnil
      exact Nat.le_refl 0
    | cons last revInit =>
      let init := revInit.reverse
      have hL : L = init ++ [last] := by
        have := congrArg List.reverse hrev
        simpa [init] using this
      -- Every element in `init` has weight `≥ w last`!
      have hge_last : ∀ x ∈ init, w last ≤ w x := by
        have hgen : ∀ (xs : List (Fin n)), SortedDesc w (xs ++ [last]) → ∀ x ∈ xs, w last ≤ w x := by
          intro xs
          induction xs with
          | nil => intro _ x hx; cases hx
          | cons a as ihas =>
            intro hs x hx
            cases hx with
            | head =>
              exact sortedDesc_head_ge hs last (List.mem_append_right as (List.Mem.head []))
            | tail _ h =>
              exact ihas (sortedDesc_tail hs) x h
        exact hgen init (hL ▸ hsort)
      -- Shifted weight function `w' x = w x - w last`!
      let w' : Fin n → Nat := fun x => w x - w last
      have hsort_init : SortedDesc w' init := by
        have hgen : ∀ (xs : List (Fin n)), SortedDesc w (xs ++ [last]) → SortedDesc w' xs := by
          intro xs
          induction xs with
          | nil => intro _; exact SortedDesc.nil
          | cons a as ihas =>
            intro hs
            cases as with
            | nil => exact SortedDesc.single a
            | cons b bs =>
              cases hs with
              | cons hab htail =>
                have hba' : w' b ≤ w' a := by dsimp only [w']; omega
                exact SortedDesc.cons hba' (ihas htail)
        exact hgen init (hL ▸ hsort)
      -- Weight decomposition: `weightOn w S (init ++ [last]) = weightOn w' S init + w last * countOn S (init ++ [last])`.
      have hdecomp : ∀ (S : FinSet n),
          weightOn w S (init ++ [last]) =
            weightOn w' S init + w last * countOn S (init ++ [last]) := by
        intro S
        rw [weightOn_append, countOn_append]
        have hinit_dec : ∀ (xs : List (Fin n)), (∀ x ∈ xs, w last ≤ w x) →
            weightOn w S xs = weightOn w' S xs + w last * countOn S xs := by
          intro xs hxs
          induction xs with
          | nil => simp [weightOn, countOn]
          | cons a as ihas =>
            have ha := hxs a (List.Mem.head as)
            have ht := ihas (fun x hx => hxs x (List.Mem.tail a hx))
            simp only [weightOn, countOn]
            rw [ht]
            cases S a with
            | false => simp
            | true =>
              simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]
              dsimp only [w']
              omega
        rw [hinit_dec init hge_last]
        simp only [weightOn, countOn, Nat.add_zero]
        cases S last <;> simp [Nat.mul_add] <;> omega
      -- Apply IH on `init` with `w'`!
      have hlen_init : init.length ≤ m' := by
        rw [hL, List.length_append] at hlen
        simp only [List.length_singleton] at hlen
        omega
      have hpref_init : ∀ k, k ≤ init.length → countOn I (init.take k) ≤ countOn G (init.take k) := by
        intro k hk
        have htake : L.take k = init.take k := by
          rw [hL, List.take_append_of_le_length hk]
        have hkL : k ≤ L.length := by
          rw [hL, List.length_append]; omega
        rw [← htake]
        exact hpref k hkL
      have hih := ih w' init I G hlen_init hsort_init hpref_init
      have hfull_cnt : countOn I L ≤ countOn G L := by
        have := hpref L.length (Nat.le_refl _)
        simpa [List.take_length] using this
      rw [hL] at hfull_cnt ⊢
      rw [hdecomp I, hdecomp G]
      have hmul : w last * countOn I (init ++ [last]) ≤ w last * countOn G (init ++ [last]) :=
        Nat.mul_le_mul_left (w last) hfull_cnt
      omega

/-! ### Part 7: Main Theorem — Rado–Edmonds Matroid Greedy Theorem -/

/-- **Rado–Edmonds Matroid Greedy Theorem (Rado 1957, Edmonds 1971)**:
    For every finite matroid `M` on `Fin n` and weight function `w : Fin n → Nat`,
    the greedy solution `G = greedy M w` is:
    1. **Independent**: `M.indep G = true`,
    2. **Maximal (a Basis)**: no element `e ∉ G` can be added to `G` while preserving independence
       (and hence `card I ≤ card G` for every independent set `I`), and
    3. **Maximum Weight**: `totalWeight w I ≤ totalWeight w G` for every independent set `I`. -/
theorem matroid_greedy_optimal {n : Nat} (M : Matroid n) (w : Fin n → Nat) :
    let G := greedy M w
    M.indep G = true ∧
    (∀ e : Fin n, G e = false → M.indep (addElem e G) = false) ∧
    (∀ I : FinSet n, M.indep I = true → card I ≤ card G) ∧
    (∀ I : FinSet n, M.indep I = true → totalWeight w I ≤ totalWeight w G) := by
  intro G
  let L := sortDesc w (List.finRange n)
  have hnd : L.Nodup := sortDesc_nodup w (List.nodup_finRange n)
  have hfull : ∀ e : Fin n, e ∈ L := fun e => (mem_sortDesc w).mpr (List.mem_finRange e)
  have hsort : SortedDesc w L := sortDesc_sorted w (List.finRange n)
  have hG_indep : M.indep G = true := greedyPass_indep M L emptySet M.empty_indep
  have hG_max : ∀ e : Fin n, G e = false → M.indep (addElem e G) = false :=
    fun e he => greedyPass_maximal_on M L emptySet e (hfull e) he
  refine ⟨hG_indep, hG_max, ?_, ?_⟩
  · intro I hI
    by_cases hlt : card G < card I
    · exfalso
      obtain ⟨e, _, heG, hind⟩ := M.augment G I hG_indep hI hlt
      have hdep := hG_max e heG
      rw [hdep] at hind
      cases hind
    · omega
  · intro I hI
    show weightOn w I (List.finRange n) ≤ weightOn w G (List.finRange n)
    rw [← weightOn_sortDesc w I (List.finRange n), ← weightOn_sortDesc w G (List.finRange n)]
    exact abel_summation L.length w L I G (Nat.le_refl _) hsort
      (fun k _ => greedy_prefix_dominance M L hnd hfull I hI k)

end Algorithms.MatroidGreedyTheorem

#print axioms Algorithms.MatroidGreedyTheorem.greedy_prefix_dominance
#print axioms Algorithms.MatroidGreedyTheorem.abel_summation
#print axioms Algorithms.MatroidGreedyTheorem.matroid_greedy_optimal
