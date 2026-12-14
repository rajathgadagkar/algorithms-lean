namespace Algorithms.EditDistanceLevenshtein

/-- An edit script transforming `xs` into `ys` via zero-cost matches and unit-cost
    substitutions, deletions, and insertions. -/
inductive EditScript (α : Type u) : List α → List α → Type u where
  | nil : EditScript α [] []
  | match_ (x : α) {xs ys : List α} : EditScript α xs ys → EditScript α (x :: xs) (x :: ys)
  | sub (x y : α) {xs ys : List α} : EditScript α xs ys → EditScript α (x :: xs) (y :: ys)
  | del (x : α) {xs ys : List α} : EditScript α xs ys → EditScript α (x :: xs) ys
  | ins (y : α) {xs ys : List α} : EditScript α xs ys → EditScript α xs (y :: ys)

/-- The Levenshtein cost of an edit script (matches cost 0; sub/del/ins cost 1). -/
def EditScript.cost {α : Type u} : {xs ys : List α} → EditScript α xs ys → Nat
  | _, _, .nil => 0
  | _, _, .match_ _ s => s.cost
  | _, _, .sub _ _ s => 1 + s.cost
  | _, _, .del _ s => 1 + s.cost
  | _, _, .ins _ s => 1 + s.cost

/-- Total number of operations in an edit script (used for termination of composition). -/
def EditScript.size {α : Type u} : {xs ys : List α} → EditScript α xs ys → Nat
  | _, _, .nil => 0
  | _, _, .match_ _ s => 1 + s.size
  | _, _, .sub _ _ s => 1 + s.size
  | _, _, .del _ s => 1 + s.size
  | _, _, .ins _ s => 1 + s.size

/-- Identity edit script transforming `xs` into `xs` with zero cost. -/
def EditScript.id {α : Type u} : (xs : List α) → EditScript α xs xs
  | [] => .nil
  | x :: xs => .match_ x (EditScript.id xs)

theorem EditScript.id_cost {α : Type u} : ∀ (xs : List α), (EditScript.id xs).cost = 0
  | [] => rfl
  | _ :: xs => EditScript.id_cost xs

/-- An edit script of cost 0 can only exist between identical lists. -/
theorem EditScript.eq_of_cost_zero {α : Type u} :
    ∀ {xs ys : List α} (s : EditScript α xs ys), s.cost = 0 → xs = ys
  | _, _, .nil, _ => rfl
  | _, _, .match_ x s, h => by
    have ih := EditScript.eq_of_cost_zero s h
    rw [ih]
  | _, _, .sub _ _ _, h => by simp [EditScript.cost] at h
  | _, _, .del _ _, h => by simp [EditScript.cost] at h
  | _, _, .ins _ _, h => by simp [EditScript.cost] at h

/-- Inverse edit script transforming `ys` back into `xs` with identical cost. -/
def EditScript.inv {α : Type u} : {xs ys : List α} → EditScript α xs ys → EditScript α ys xs
  | _, _, .nil => .nil
  | _, _, .match_ x s => .match_ x s.inv
  | _, _, .sub x y s => .sub y x s.inv
  | _, _, .del x s => .ins x s.inv
  | _, _, .ins y s => .del y s.inv

theorem EditScript.inv_cost {α : Type u} :
    ∀ {xs ys : List α} (s : EditScript α xs ys), s.inv.cost = s.cost
  | _, _, .nil => rfl
  | _, _, .match_ _ s => EditScript.inv_cost s
  | _, _, .sub _ _ s => by simp [EditScript.inv, EditScript.cost, EditScript.inv_cost s]
  | _, _, .del _ s => by simp [EditScript.inv, EditScript.cost, EditScript.inv_cost s]
  | _, _, .ins _ s => by simp [EditScript.inv, EditScript.cost, EditScript.inv_cost s]

/-- Sequential composition of edit scripts `xs → ys` and `ys → zs`. -/
def EditScript.comp {α : Type u} {xs ys zs : List α}
    (s1 : EditScript α xs ys) (s2 : EditScript α ys zs) : EditScript α xs zs :=
  match s1, s2 with
  | .del x s1, s2 => .del x (EditScript.comp s1 s2)
  | .nil, .ins z s2 => .ins z (EditScript.comp .nil s2)
  | .match_ x s1, .ins z s2 => .ins z (EditScript.comp (.match_ x s1) s2)
  | .sub x y s1, .ins z s2 => .ins z (EditScript.comp (.sub x y s1) s2)
  | .ins y s1, .ins z s2 => .ins z (EditScript.comp (.ins y s1) s2)
  | .nil, .nil => .nil
  | .match_ x s1, .match_ _ s2 => .match_ x (EditScript.comp s1 s2)
  | .match_ x s1, .sub _ z s2 => .sub x z (EditScript.comp s1 s2)
  | .match_ x s1, .del _ s2 => .del x (EditScript.comp s1 s2)
  | .sub x _ s1, .match_ y s2 => .sub x y (EditScript.comp s1 s2)
  | .sub x _ s1, .sub _ z s2 => .sub x z (EditScript.comp s1 s2)
  | .sub x _ s1, .del _ s2 => .del x (EditScript.comp s1 s2)
  | .ins _ s1, .match_ y s2 => .ins y (EditScript.comp s1 s2)
  | .ins _ s1, .sub _ z s2 => .ins z (EditScript.comp s1 s2)
  | .ins _ s1, .del _ s2 => EditScript.comp s1 s2
termination_by s1.size + s2.size
decreasing_by all_goals (simp [EditScript.size]; try omega)

/-- Subadditivity of edit script composition: `(s1.comp s2).cost ≤ s1.cost + s2.cost`. -/
theorem EditScript.comp_cost_le {α : Type u} {xs ys zs : List α}
    (s1 : EditScript α xs ys) (s2 : EditScript α ys zs) :
    (EditScript.comp s1 s2).cost ≤ s1.cost + s2.cost := by
  match s1, s2 with
  | .del x s1, s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .nil, .ins z s2 =>
    have ih := EditScript.comp_cost_le .nil s2
    simp only [EditScript.comp, EditScript.cost] at ih ⊢
    omega
  | .match_ x s1, .ins z s2 =>
    have ih := EditScript.comp_cost_le (.match_ x s1) s2
    simp only [EditScript.comp, EditScript.cost] at ih ⊢
    omega
  | .sub x y s1, .ins z s2 =>
    have ih := EditScript.comp_cost_le (.sub x y s1) s2
    simp only [EditScript.comp, EditScript.cost] at ih ⊢
    omega
  | .ins y s1, .ins z s2 =>
    have ih := EditScript.comp_cost_le (.ins y s1) s2
    simp only [EditScript.comp, EditScript.cost] at ih ⊢
    omega
  | .nil, .nil => simp [EditScript.comp, EditScript.cost]
  | .match_ x s1, .match_ _ s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .match_ x s1, .sub _ z s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .match_ x s1, .del _ s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .sub x _ s1, .match_ y s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .sub x _ s1, .sub _ z s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .sub x _ s1, .del _ s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .ins _ s1, .match_ y s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .ins _ s1, .sub _ z s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
  | .ins _ s1, .del _ s2 =>
    have ih := EditScript.comp_cost_le s1 s2
    simp only [EditScript.comp, EditScript.cost]
    omega
termination_by s1.size + s2.size
decreasing_by all_goals (simp [EditScript.size]; try omega)

/-- Wagner–Fischer (1974) dynamic programming recurrence for Levenshtein edit distance. -/
def editDist {α : Type u} [DecidableEq α] : List α → List α → Nat
  | [], ys => ys.length
  | x :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
    if x = y then
      editDist xs ys
    else
      1 + min (editDist xs ys) (min (editDist xs (y :: ys)) (editDist (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

theorem editDist_nil_right {α : Type u} [DecidableEq α] : ∀ (xs : List α), editDist xs [] = xs.length
  | [] => by simp [editDist]
  | _ :: _ => by simp [editDist]

/-- Constructive witness extraction producing an optimal edit script achieving `editDist xs ys`. -/
def editScript {α : Type u} [DecidableEq α] : (xs ys : List α) → EditScript α xs ys
  | [], [] => .nil
  | [], y :: ys => .ins y (editScript [] ys)
  | x :: xs, [] => .del x (editScript xs [])
  | x :: xs, y :: ys =>
    if h : x = y then
      h ▸ .match_ x (editScript xs ys)
    else
      let dSub := editDist xs ys
      let dDel := editDist xs (y :: ys)
      let dIns := editDist (x :: xs) ys
      if dSub ≤ dDel ∧ dSub ≤ dIns then
        .sub x y (editScript xs ys)
      else if dDel ≤ dIns then
        .del x (editScript xs (y :: ys))
      else
        .ins y (editScript (x :: xs) ys)
termination_by xs ys => xs.length + ys.length

/-- The extracted witness `editScript xs ys` has cost exactly `editDist xs ys`. -/
theorem editScript_cost {α : Type u} [DecidableEq α] (xs ys : List α) :
    (editScript xs ys).cost = editDist xs ys := by
  match xs, ys with
  | [], [] => simp [editScript, EditScript.cost, editDist]
  | [], y :: ys =>
    simp only [editScript, EditScript.cost, editDist, List.length_cons]
    have ih := editScript_cost [] ys
    simp only [editDist] at ih
    omega
  | x :: xs, [] =>
    simp only [editScript, EditScript.cost, editDist]
    have ih := editScript_cost xs []
    rw [editDist_nil_right] at ih
    omega
  | x :: xs, y :: ys =>
    simp only [editScript, editDist]
    split
    · rename_i hxy
      subst hxy
      exact editScript_cost xs ys
    · split
      · simp only [EditScript.cost]
        have ih := editScript_cost xs ys
        omega
      · split
        · simp only [EditScript.cost]
          have ih := editScript_cost xs (y :: ys)
          omega
        · simp only [EditScript.cost]
          have ih := editScript_cost (x :: xs) ys
          omega
termination_by xs.length + ys.length

/-- Substitution/match one-step bound on `editDist`. -/
theorem editDist_cons_cons_le {α : Type u} [DecidableEq α] (x y : α) (xs ys : List α) :
    editDist (x :: xs) (y :: ys) ≤ 1 + editDist xs ys := by
  simp only [editDist]
  split <;> omega

mutual
/-- Inserting a head on the left increases `editDist` by at most 1. -/
theorem editDist_cons_left_le {α : Type u} [DecidableEq α] (x : α) (xs ys : List α) :
    editDist (x :: xs) ys ≤ 1 + editDist xs ys := by
  match ys with
  | [] =>
    rw [editDist_nil_right, editDist_nil_right]
    simp only [List.length_cons]
    omega
  | y :: ys' =>
    simp only [editDist]
    split
    · have h := editDist_le_cons_right y xs ys'
      omega
    · omega
termination_by xs.length + ys.length

/-- Inserting a head on the right increases `editDist` by at most 1. -/
theorem editDist_cons_right_le {α : Type u} [DecidableEq α] (y : α) (xs ys : List α) :
    editDist xs (y :: ys) ≤ 1 + editDist xs ys := by
  match xs with
  | [] =>
    simp only [editDist, List.length_cons]
    omega
  | x :: xs' =>
    simp only [editDist]
    split
    · have h := editDist_le_cons_left x xs' ys
      omega
    · omega
termination_by xs.length + ys.length

/-- Removing a head on the left increases `editDist` by at most 1. -/
theorem editDist_le_cons_left {α : Type u} [DecidableEq α] (x : α) (xs ys : List α) :
    editDist xs ys ≤ 1 + editDist (x :: xs) ys := by
  match ys with
  | [] =>
    rw [editDist_nil_right, editDist_nil_right]
    simp only [List.length_cons]
    omega
  | y :: ys' =>
    simp only [editDist]
    split
    · have h := editDist_cons_right_le y xs ys'
      omega
    · have h1 := editDist_cons_right_le y xs ys'
      have h2 := editDist_le_cons_left x xs ys'
      omega
termination_by xs.length + ys.length

/-- Removing a head on the right increases `editDist` by at most 1. -/
theorem editDist_le_cons_right {α : Type u} [DecidableEq α] (y : α) (xs ys : List α) :
    editDist xs ys ≤ 1 + editDist xs (y :: ys) := by
  match xs with
  | [] =>
    simp only [editDist, List.length_cons]
    omega
  | x :: xs' =>
    simp only [editDist]
    split
    · have h := editDist_cons_left_le x xs' ys
      omega
    · have h1 := editDist_cons_left_le x xs' ys
      have h2 := editDist_le_cons_right y xs' ys
      omega
termination_by xs.length + ys.length
end

/-- Optimality of `editDist`: every valid edit script from `xs` to `ys` costs at least `editDist xs ys`. -/
theorem editDist_le_cost {α : Type u} [DecidableEq α] :
    ∀ {xs ys : List α} (s : EditScript α xs ys), editDist xs ys ≤ s.cost
  | [], [], .nil => by simp [editDist, EditScript.cost]
  | _ :: _, _ :: _, .match_ x s => by
    simp only [editDist, ↓reduceIte, EditScript.cost]
    exact editDist_le_cost s
  | _ :: xs, _ :: ys, .sub x y s => by
    have h1 := editDist_cons_cons_le x y xs ys
    have ih := editDist_le_cost s
    simp only [EditScript.cost]
    omega
  | _ :: xs, ys, .del x s => by
    have h1 := editDist_cons_left_le x xs ys
    have ih := editDist_le_cost s
    simp only [EditScript.cost]
    omega
  | xs, _ :: ys, .ins y s => by
    have h1 := editDist_cons_right_le y xs ys
    have ih := editDist_le_cost s
    simp only [EditScript.cost]
    omega

/-- Exactness of Wagner–Fischer DP: `editDist xs ys` is attained by `editScript xs ys`
    and is a lower bound on all valid edit scripts. -/
theorem editDist_exact {α : Type u} [DecidableEq α] (xs ys : List α) :
    (editScript xs ys).cost = editDist xs ys ∧
    (∀ s : EditScript α xs ys, editDist xs ys ≤ s.cost) :=
  ⟨editScript_cost xs ys, fun s => editDist_le_cost s⟩

/-- Metric Axiom 1 (Identity of indiscernibles): `editDist xs ys = 0 ↔ xs = ys`. -/
theorem editDist_eq_zero_iff {α : Type u} [DecidableEq α] (xs ys : List α) :
    editDist xs ys = 0 ↔ xs = ys := by
  constructor
  · intro h
    have hcost : (editScript xs ys).cost = 0 := by
      rw [editScript_cost]
      exact h
    exact EditScript.eq_of_cost_zero (editScript xs ys) hcost
  · intro h
    subst h
    have hle := editDist_le_cost (EditScript.id xs)
    rw [EditScript.id_cost] at hle
    omega

/-- Metric Axiom 2 (Symmetry): `editDist xs ys = editDist ys xs`. -/
theorem editDist_symm {α : Type u} [DecidableEq α] (xs ys : List α) :
    editDist xs ys = editDist ys xs := by
  have h1 : editDist ys xs ≤ editDist xs ys := by
    have hle := editDist_le_cost (editScript xs ys).inv
    rw [EditScript.inv_cost, editScript_cost] at hle
    exact hle
  have h2 : editDist xs ys ≤ editDist ys xs := by
    have hle := editDist_le_cost (editScript ys xs).inv
    rw [EditScript.inv_cost, editScript_cost] at hle
    exact hle
  omega

/-- Metric Axiom 3 (Triangle inequality): `editDist xs zs ≤ editDist xs ys + editDist ys zs`. -/
theorem editDist_triangle {α : Type u} [DecidableEq α] (xs ys zs : List α) :
    editDist xs zs ≤ editDist xs ys + editDist ys zs := by
  have hle := editDist_le_cost (EditScript.comp (editScript xs ys) (editScript ys zs))
  have hcomp := EditScript.comp_cost_le (editScript xs ys) (editScript ys zs)
  rw [editScript_cost, editScript_cost] at hcomp
  omega

#print axioms editDist_exact
#print axioms editDist_eq_zero_iff
#print axioms editDist_symm
#print axioms editDist_triangle

end Algorithms.EditDistanceLevenshtein
