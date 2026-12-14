/-
  Theorem 50: 2D Convex Hull: Cross-Product Orientation & Andrew's Monotone Chain
  (Graham 1972, Andrew 1979)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.ConvexHullMonotoneChain

/-- A 2D integer point `(x, y)`. -/
abbrev Pt := Int × Int

/-- Signed 2D cross-product orientation of the ordered triple `(a, b, c)`:
    - `> 0`: strict counterclockwise (left) turn `a → b → c`
    - `= 0`: collinear
    - `< 0`: strict clockwise (right) turn `a → b → c` -/
def orient (a b c : Pt) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Lexicographic order `a ≤ b` on 2D points (by `x`, breaking ties by `y`). -/
def ptLe (a b : Pt) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Strict lexicographic order `a < b` on 2D points. -/
def ptLt (a b : Pt) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-! ### Part 1: Orientation Algebraic Laws -/

/-- **Antisymmetry:** Swapping the second and third points negates orientation. -/
theorem orient_antisymm (a b c : Pt) :
    orient a c b = -orient a b c := by
  unfold orient
  have h1 : (c.1 - a.1) * (b.2 - a.2) = (b.2 - a.2) * (c.1 - a.1) := Int.mul_comm _ _
  have h2 : (c.2 - a.2) * (b.1 - a.1) = (b.1 - a.1) * (c.2 - a.2) := Int.mul_comm _ _
  omega

/-- **Cyclic Symmetry:** Cyclic permutation `(a, b, c) ↦ (b, c, a)` preserves orientation. -/
theorem orient_cyclic (a b c : Pt) :
    orient b c a = orient a b c := by
  unfold orient
  have e1 : (c.1 - b.1) * (a.2 - b.2) =
      c.1 * a.2 - c.1 * b.2 - b.1 * a.2 + b.1 * b.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have e2 : (c.2 - b.2) * (a.1 - b.1) =
      c.2 * a.1 - c.2 * b.1 - b.2 * a.1 + b.2 * b.1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have e3 : (b.1 - a.1) * (c.2 - a.2) =
      b.1 * c.2 - b.1 * a.2 - a.1 * c.2 + a.1 * a.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have e4 : (b.2 - a.2) * (c.1 - a.1) =
      b.2 * c.1 - b.2 * a.1 - a.2 * c.1 + a.2 * a.1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1 : c.1 * a.2 = a.2 * c.1 := Int.mul_comm _ _
  have c2 : c.1 * b.2 = b.2 * c.1 := Int.mul_comm _ _
  have c3 : b.1 * b.2 = b.2 * b.1 := Int.mul_comm _ _
  have c4 : c.2 * a.1 = a.1 * c.2 := Int.mul_comm _ _
  have c5 : c.2 * b.1 = b.1 * c.2 := Int.mul_comm _ _
  have c6 : a.1 * a.2 = a.2 * a.1 := Int.mul_comm _ _
  omega

/-- **Translation Invariance:** Shifting all three points by `t` preserves orientation. -/
theorem orient_translate (a b c t : Pt) :
    orient (a.1 + t.1, a.2 + t.2) (b.1 + t.1, b.2 + t.2) (c.1 + t.1, c.2 + t.2) =
      orient a b c := by
  unfold orient
  have h1 : b.1 + t.1 - (a.1 + t.1) = b.1 - a.1 := by omega
  have h2 : c.2 + t.2 - (a.2 + t.2) = c.2 - a.2 := by omega
  have h3 : b.2 + t.2 - (a.2 + t.2) = b.2 - a.2 := by omega
  have h4 : c.1 + t.1 - (a.1 + t.1) = c.1 - a.1 := by omega
  rw [h1, h2, h3, h4]

/-- Degenerate orientations with repeated points vanish. -/
theorem orient_self_right (a b : Pt) : orient a b b = 0 := by
  unfold orient
  have h1 : (b.1 - a.1) * (b.2 - a.2) = (b.2 - a.2) * (b.1 - a.1) := Int.mul_comm _ _
  omega

theorem orient_self_left (a b : Pt) : orient a b a = 0 := by
  unfold orient
  simp

/-- Four-point orientation identity:
    `orient u p q = orient u w q + orient w p q - orient u w p`. -/
theorem orient_four_pt (u w p q : Pt) :
    orient u p q = orient u w q + orient w p q - orient u w p := by
  -- Shift by `-u` so `u` is at the origin
  have hu : orient u p q = orient (0, 0) (p.1 - u.1, p.2 - u.2) (q.1 - u.1, q.2 - u.2) := by
    unfold orient; simp
  have h1 : orient u w q = orient (0, 0) (w.1 - u.1, w.2 - u.2) (q.1 - u.1, q.2 - u.2) := by
    unfold orient; simp
  have h2 : orient u w p = orient (0, 0) (w.1 - u.1, w.2 - u.2) (p.1 - u.1, p.2 - u.2) := by
    unfold orient; simp
  have h3 : orient w p q =
      orient (w.1 - u.1, w.2 - u.2) (p.1 - u.1, p.2 - u.2) (q.1 - u.1, q.2 - u.2) := by
    unfold orient
    have a1 : p.1 - u.1 - (w.1 - u.1) = p.1 - w.1 := by omega
    have a2 : q.2 - u.2 - (w.2 - u.2) = q.2 - w.2 := by omega
    have a3 : p.2 - u.2 - (w.2 - u.2) = p.2 - w.2 := by omega
    have a4 : q.1 - u.1 - (w.1 - u.1) = q.1 - w.1 := by omega
    rw [a1, a2, a3, a4]
  rw [hu, h1, h2, h3]
  generalize w.1 - u.1 = wx, w.2 - u.2 = wy, p.1 - u.1 = px, p.2 - u.2 = py,
             q.1 - u.1 = qx, q.2 - u.2 = qy
  unfold orient
  simp only [Int.sub_zero]
  have e1 : (px - wx) * (qy - wy) = px * qy - px * wy - wx * qy + wx * wy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (py - wy) * (qx - wx) = py * qx - py * wx - wy * qx + wy * wx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have c1 : wx * wy = wy * wx := Int.mul_comm _ _
  have c2 : px * wy = wy * px := Int.mul_comm _ _
  have c3 : py * wx = wx * py := Int.mul_comm _ _
  omega

/-! ### Lexicographic Order Lemmas -/

theorem ptLe_refl (a : Pt) : ptLe a a :=
  Or.inr ⟨rfl, Int.le_refl _⟩

theorem ptLe_of_ptLt {a b : Pt} (h : ptLt a b) : ptLe a b := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Int.le_of_lt h2⟩

theorem ptLt_trans {a b c : Pt} (hab : ptLt a b) (hbc : ptLt b c) : ptLt a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem ptLe_antisymm {a b : Pt} (hab : ptLe a b) (hba : ptLe b a) : a = b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩ <;>
    first | omega | (congr 1 <;> omega)

theorem ptLe_x {a b : Pt} (h : ptLe a b) : a.1 ≤ b.1 := by
  rcases h with h1 | ⟨h1, _⟩ <;> omega

theorem ptLt_x {a b : Pt} (h : ptLt a b) : a.1 ≤ b.1 :=
  ptLe_x (ptLe_of_ptLt h)

/-! ### Key 2D Geometric Lemmas -/

/-- Exact 2D Cramer identity for three vectors `u, v, w`:
    `vx * (ux * wy - uy * wx) = ux * (vx * wy - vy * wx) + wx * (ux * vy - uy * vx)`. -/
private theorem cramer_2d (ux uy vx vy wx wy : Int) :
    vx * (ux * wy - uy * wx) =
      ux * (vx * wy - vy * wx) + wx * (ux * vy - uy * vx) := by
  grind

/-- Helper: if `c > 0` and `c * x ≥ 0`, then `x ≥ 0`. -/
private theorem nonneg_of_pos_mul_nonneg {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hneg : x < 0 := by omega
    have hprod : c * x < 0 := by
      have : 0 < c * (-x) := Int.mul_pos hc (by omega)
      have heq : c * (-x) = -(c * x) := Int.mul_neg c x
      omega
    omega

/-- **Convex Chain Transitivity:**
    If `a < b < c < d` lexicographically and both `(a, b, c)` and `(b, c, d)` turn strictly left,
    then `(a, b, d)` and `(a, c, d)` also turn strictly left. -/
theorem orient_trans_lex {a b c d : Pt}
    (hab : ptLt a b) (hbc : ptLt b c) (hcd : ptLt c d)
    (h1 : 0 < orient a b c) (h2 : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  let ux := b.1 - a.1; let uy := b.2 - a.2
  let vx := c.1 - b.1; let vy := c.2 - b.2
  let wx := d.1 - c.1; let wy := d.2 - c.2
  have hux : 0 ≤ ux := by have := ptLt_x hab; omega
  have hvx_ge : 0 ≤ vx := by have := ptLt_x hbc; omega
  have hwx : 0 ≤ wx := by have := ptLt_x hcd; omega
  have huv : orient a b c = ux * vy - uy * vx := by
    unfold orient; grind
  have hvw : orient b c d = vx * wy - vy * wx := by
    unfold orient; grind
  have huv_pos : 0 < ux * vy - uy * vx := by omega
  have hvw_pos : 0 < vx * wy - vy * wx := by omega
  -- Show `vx > 0` (cannot be 0 since `vy > 0` and `wx ≥ 0` would give `vx * wy - vy * wx ≤ 0`)
  have hvx_pos : 0 < vx := by
    by_cases hv0 : vx = 0
    · rcases hbc with hlt | ⟨_, hylt⟩
      · omega
      · have hvy_pos : 0 < vy := by omega
        have hprod : 0 ≤ vy * wx := Int.mul_nonneg (by omega) hwx
        rw [hv0, Int.zero_mul] at hvw_pos
        omega
    · omega
  have hcr := cramer_2d ux uy vx vy wx wy
  have hterm1 : 0 ≤ ux * (vx * wy - vy * wx) := Int.mul_nonneg hux (by omega)
  have hterm2 : 0 ≤ wx * (ux * vy - uy * vx) := Int.mul_nonneg hwx (by omega)
  have huw_nonneg : 0 ≤ ux * wy - uy * wx :=
    nonneg_of_pos_mul_nonneg hvx_pos (by omega)
  have habd : orient a b d = (ux * vy - uy * vx) + (ux * wy - uy * wx) := by
    unfold orient; grind
  have hacd : orient a c d = (ux * wy - uy * wx) + (vx * wy - vy * wx) := by
    unfold orient; grind
  exact ⟨by omega, by omega⟩

/-- **Right-Extension Lemma:**
    If `a < b < p`, `q ≤ b`, `(a, b, p)` turns strictly left, and `q` lies on or above `a → b`,
    then `q` also lies on or above `b → p`. -/
theorem orient_right_ext {a b p q : Pt}
    (hab : ptLt a b) (hbp : ptLt b p) (hqb : ptLe q b)
    (habp : 0 < orient a b p) (habq : 0 ≤ orient a b q) :
    0 ≤ orient b p q := by
  let ux := b.1 - a.1; let uy := b.2 - a.2
  let vx := p.1 - b.1; let vy := p.2 - b.2
  let rx := b.1 - q.1; let ry := b.2 - q.2
  have hux_ge : 0 ≤ ux := by have := ptLt_x hab; omega
  have hvx_ge : 0 ≤ vx := by have := ptLt_x hbp; omega
  have hrx_ge : 0 ≤ rx := by have := ptLe_x hqb; omega
  have huv : orient a b p = ux * vy - uy * vx := by
    unfold orient; grind
  have hru : orient a b q = rx * uy - ry * ux := by
    unfold orient; grind
  have hrv : orient b p q = rx * vy - ry * vx := by
    unfold orient; grind
  have huv_pos : 0 < ux * vy - uy * vx := by omega
  have hru_nonneg : 0 ≤ rx * uy - ry * ux := by omega
  -- `ux` must be `> 0` (if `ux = 0`, then `uy > 0` and `vx ≥ 0` force `orient a b p ≤ 0`)
  have hux_pos : 0 < ux := by
    by_cases hu0 : ux = 0
    · rcases hab with hlt | ⟨_, hylt⟩
      · omega
      · have huy_pos : 0 < uy := by omega
        have hprod : 0 ≤ uy * vx := Int.mul_nonneg (by omega) hvx_ge
        rw [hu0, Int.zero_mul] at huv_pos
        omega
    · omega
  have hcr := cramer_2d rx ry ux uy vx vy
  have hterm1 : 0 ≤ rx * (ux * vy - uy * vx) := Int.mul_nonneg hrx_ge (by omega)
  have hterm2 : 0 ≤ vx * (rx * uy - ry * ux) := Int.mul_nonneg hvx_ge hru_nonneg
  have hrv_nonneg : 0 ≤ rx * vy - ry * vx :=
    nonneg_of_pos_mul_nonneg hux_pos (by omega)
  omega

/-- **Affine Interpolation Lemma:**
    If `b ≤ u < q ≤ w < p`, both `u` and `w` lie on or above `b → p`, and `q` lies on or above
    `u → w`, then `q` lies on or above `b → p`. -/
theorem orient_interp {b u w p q : Pt}
    (hbu : ptLe b u) (huq : ptLt u q) (hqw : ptLe q w) (hwp : ptLt w p)
    (hbpu : 0 ≤ orient b p u) (hbpw : 0 ≤ orient b p w) (huwq : 0 ≤ orient u w q) :
    0 ≤ orient b p q := by
  have hpx : 0 ≤ p.1 - b.1 := by
    have := ptLe_x hbu; have := ptLt_x huq; have := ptLe_x hqw; have := ptLt_x hwp; omega
  have hl1 : 0 ≤ w.1 - q.1 := by have := ptLe_x hqw; omega
  have hl2 : 0 ≤ q.1 - u.1 := by have := ptLt_x huq; omega
  by_cases hΔ : w.1 = u.1
  · -- Vertical segment `u.1 = q.1 = w.1` with `u.2 < q.2`
    have hqx : q.1 = u.1 := by omega
    have hqy : u.2 < q.2 := by
      rcases huq with hlt | ⟨_, hylt⟩
      · omega
      · exact hylt
    have hdiff : orient b p q - orient b p u = (p.1 - b.1) * (q.2 - u.2) := by
      unfold orient; grind
    have hprod : 0 ≤ (p.1 - b.1) * (q.2 - u.2) := Int.mul_nonneg hpx (by omega)
    omega
  · -- Non-vertical segment `Δ = w.1 - u.1 > 0`
    have hΔpos : 0 < w.1 - u.1 := by omega
    have hid : (w.1 - u.1) * orient b p q =
        (w.1 - q.1) * orient b p u + (q.1 - u.1) * orient b p w +
          (p.1 - b.1) * orient u w q := by
      unfold orient; grind
    have h1 : 0 ≤ (w.1 - q.1) * orient b p u := Int.mul_nonneg hl1 hbpu
    have h2 : 0 ≤ (q.1 - u.1) * orient b p w := Int.mul_nonneg hl2 hbpw
    have h3 : 0 ≤ (p.1 - b.1) * orient u w q := Int.mul_nonneg hpx huwq
    exact nonneg_of_pos_mul_nonneg hΔpos (by omega)


/-! ### Andrew's Monotone Chain: Lower Hull Builder -/

/-- A list of points in left-to-right order is a **strictly convex lower chain**
    if it is strictly increasing lexicographically and every consecutive triple
    makes a strict left turn (`orient a b c > 0`). -/
def IsLowerChain : List Pt → Prop
  | [] => True
  | [_] => True
  | [a, b] => ptLt a b
  | a :: b :: c :: rest => ptLt a b ∧ 0 < orient a b c ∧ IsLowerChain (b :: c :: rest)

/-- Reverse-order stack predicate corresponding to `IsLowerChain`
    (head of stack = rightmost point of the lower chain). -/
def IsLowerStack : List Pt → Prop
  | [] => True
  | [_] => True
  | [b, a] => ptLt a b
  | c :: b :: a :: rest => ptLt b c ∧ 0 < orient a b c ∧ IsLowerStack (b :: a :: rest)

/-- Consecutive directed edges `(u, v)` of a left-to-right chain. -/
def chainEdges : List Pt → List (Pt × Pt)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: chainEdges (b :: rest)

/-- Consecutive directed edges `(u, v)` of a reverse-order stack `st`
    (so `v :: u :: rest` yields edge `(u, v)`). -/
def stackEdges : List Pt → List (Pt × Pt)
  | [] => []
  | [_] => []
  | v :: u :: rest => (u, v) :: stackEdges (u :: rest)

/-- Pop points from the lower-hull stack while the last two points and `p` make a
    non-left turn (`orient a b p ≤ 0`). -/
def popLower (p : Pt) : List Pt → List Pt
  | b :: a :: rest =>
    if orient a b p ≤ 0 then popLower p (a :: rest)
    else b :: a :: rest
  | st => st

/-- Process one new point `p` in Andrew's Monotone Chain lower-hull builder. -/
def pushLower (st : List Pt) (p : Pt) : List Pt :=
  p :: popLower p st

/-- Build the reverse-order lower-hull stack from a lexicographically sorted list of points. -/
def buildLowerStack : List Pt → List Pt → List Pt
  | st, [] => st
  | st, p :: rest => buildLowerStack (pushLower st p) rest

/-- **Andrew's Monotone Chain (Lower Hull):**
    Given lexicographically sorted points `pts`, returns the vertices of the lower hull
    in left-to-right order. -/
def buildLowerHull (pts : List Pt) : List Pt :=
  (buildLowerStack [] pts).reverse

/-! ### Helper Lemmas Relating Stack Order and Reversed Chain Order -/

private theorem isLowerStack_lex {st : List Pt} (h : IsLowerStack st) :
    st.Pairwise (fun b a => ptLt a b) := by
  induction st with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.Pairwise.cons (fun _ hm => by cases hm) List.Pairwise.nil
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [IsLowerStack] at h
        refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ hm => by cases hm) List.Pairwise.nil)
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hz]
        exact h
      | cons z zs =>
        rcases h with ⟨hyx, _, hrest⟩
        have hpw := ih hrest
        refine List.Pairwise.cons ?_ hpw
        intro w hw
        rcases List.mem_cons.mp hw with rfl | htail
        · exact hyx
        · exact ptLt_trans ((List.pairwise_cons.mp hpw).1 w htail) hyx

/-! ### Direct Reverse Equivalence -/

private theorem isLowerChain_of_isLowerStack_aux (st acc : List Pt)
    (hst : IsLowerStack st) (hacc : IsLowerChain acc)
    (hjoin1 : ∀ a b ts as, st = a :: ts → acc = b :: as → ptLt a b)
    (hjoin2 : ∀ a b c ts as, st = b :: a :: ts → acc = c :: as → 0 < orient a b c)
    (hjoin3 : ∀ a b c ts as, st = a :: ts → acc = b :: c :: as → 0 < orient a b c) :
    IsLowerChain (st.reverseAux acc) := by
  induction st generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.reverseAux]
    cases xs with
    | nil =>
      cases acc with
      | nil => exact trivial
      | cons y ys =>
        cases ys with
        | nil => exact hjoin1 x y [] [] rfl rfl
        | cons z zs =>
          exact ⟨hjoin1 x y [] (z :: zs) rfl rfl, hjoin3 x y z [] zs rfl rfl, hacc⟩
    | cons y ys =>
      have hxy : ptLt y x := by
        cases ys with
        | nil => exact hst
        | cons _ _ => exact hst.1
      have hst' : IsLowerStack (y :: ys) := by
        cases ys with
        | nil => exact trivial
        | cons _ _ => exact hst.2.2
      have hacc' : IsLowerChain (x :: acc) := by
        cases acc with
        | nil => exact trivial
        | cons b bs =>
          cases bs with
          | nil => exact hjoin1 x b (y :: ys) [] rfl rfl
          | cons c cs => exact ⟨hjoin1 x b (y :: ys) (c :: cs) rfl rfl, hjoin3 x b c (y :: ys) cs rfl rfl, hacc⟩
      apply ih (x :: acc) hst' hacc'
      · intro a b ts as ha hb
        injection ha with ha'; injection hb with hb'
        rw [← ha', ← hb']; exact hxy
      · intro a b c ts as ha hb
        injection hb with hb'
        rw [← hb']
        cases ys with
        | nil => cases ha
        | cons z zs =>
          injection ha with h1 h2
          injection h2 with h2'
          rw [← h1, ← h2']
          exact hst.2.1
      · intro a b c ts as ha hb
        injection ha with ha' hts
        injection hb with hb' hc'
        rw [← ha', ← hb']
        exact hjoin2 y x c ts as (by rw [← hts]) hc'

/-- Reversing a valid `IsLowerStack` produces a valid `IsLowerChain`. -/
theorem isLowerChain_reverse_of_isLowerStack {st : List Pt} (h : IsLowerStack st) :
    IsLowerChain st.reverse := by
  change IsLowerChain (st.reverseAux [])
  exact isLowerChain_of_isLowerStack_aux st [] h trivial
    (fun _ _ _ _ _ hb => by cases hb)
    (fun _ _ _ _ _ _ hb => by cases hb)
    (fun _ _ _ _ _ _ hb => by cases hb)

private theorem mem_chainEdges_reverseAux {st acc : List Pt} {e : Pt × Pt} :
    e ∈ chainEdges (st.reverseAux acc) ↔
      e ∈ stackEdges st ∨ e ∈ chainEdges acc ∨
      (∃ a b ts as, st = a :: ts ∧ acc = b :: as ∧ e = (a, b)) := by
  induction st generalizing acc with
  | nil =>
    simp [List.reverseAux, stackEdges]
  | cons x xs ih =>
    simp only [List.reverseAux]
    rw [ih]
    cases xs with
    | nil =>
      cases acc with
      | nil => simp [stackEdges, chainEdges]
      | cons b bs =>
        simp [stackEdges, chainEdges]
        grind
    | cons y ys =>
      cases acc with
      | nil =>
        simp [stackEdges, chainEdges]
        grind
      | cons b bs =>
        simp [stackEdges, chainEdges]
        grind

/-- Directed edges of `st.reverse` are precisely `stackEdges st`. -/
theorem mem_chainEdges_reverse {st : List Pt} {e : Pt × Pt} :
    e ∈ chainEdges st.reverse ↔ e ∈ stackEdges st := by
  change e ∈ chainEdges (st.reverseAux []) ↔ e ∈ stackEdges st
  rw [mem_chainEdges_reverseAux]
  simp [chainEdges]

/-! ### Stack Invariants and Inductive Proof of Andrew's Monotone Chain -/

/-- If `st` is a valid lower stack and `w :: u :: rest` is a stack with `b` strictly below `u`
    in `u :: rest`, then `orient b u w > 0`. -/
private theorem orient_below_top {w u : Pt} {rest : List Pt}
    (hst : IsLowerStack (w :: u :: rest)) :
    ∀ b ∈ rest, 0 < orient b u w := by
  induction rest generalizing w u with
  | nil => intro _ hb; cases hb
  | cons prev tail ih =>
    rcases hst with ⟨huw, hprev_u_w, hsub⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | htail
    · exact hprev_u_w
    · have hbu : 0 < orient b prev u := ih hsub b htail
      have hpw := isLowerStack_lex hsub
      have hbp : ptLt b prev := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b htail
      have hpu : ptLt prev u := (List.pairwise_cons.mp hpw).1 prev List.mem_cons_self
      exact (orient_trans_lex hbp hpu huw hbu hprev_u_w).2

/-- If `st = b :: a :: rest` is a valid lower stack and `orient a b p > 0` with `b < p`,
    then every edge `(u, v)` of `st` satisfies `orient u v p > 0`. -/
private theorem orient_edges_of_top_left {b a p : Pt} {rest : List Pt}
    (hst : IsLowerStack (b :: a :: rest)) (hbp : ptLt b p) (habp : 0 < orient a b p) :
    ∀ e ∈ stackEdges (b :: a :: rest), 0 < orient e.1 e.2 p := by
  induction rest generalizing b a with
  | nil =>
    intro e he
    simp only [stackEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
    exact habp
  | cons c tail ih =>
    rcases hst with ⟨hab, hcab, hsub⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · exact habp
    · have hca : ptLt c a := (List.pairwise_cons.mp (isLowerStack_lex hsub)).1 c List.mem_cons_self
      have hcap : 0 < orient c a p := (orient_trans_lex hca hab hbp hcab habp).1
      exact ih hsub (ptLt_trans hab hbp) hcap e hrest

/-- Full invariant maintained by `buildLowerStack`. -/
private structure StackInv (processed st : List Pt) : Prop where
  isLower : IsLowerStack st
  sub : ∀ v ∈ st, v ∈ processed
  edges_ge : ∀ e ∈ stackEdges st, ∀ q ∈ processed, 0 ≤ orient e.1 e.2 q
  nonempty_iff : processed = [] ↔ st = []
  head_max : ∀ h rest, st = h :: rest → ∀ q ∈ processed, ptLe q h
  last_min : ∀ bot, st.getLast? = some bot → ∀ q ∈ processed, ptLe bot q

private theorem stackInv_nil : StackInv [] [] :=
  ⟨trivial, fun _ h => (by cases h), fun _ h => (by cases h), ⟨fun _ => rfl, fun _ => rfl⟩,
   fun _ _ h => (by cases h), fun _ h => (by simp at h)⟩

/-- Core specification of `popLower p st` proved by structural induction on `st`. -/
private theorem popLower_spec (st processed : List Pt) (p : Pt)
    (hinv : StackInv processed st) (hne : st ≠ [])
    (hp : ∀ q ∈ processed, ptLt q p) :
    ∃ b rest,
      popLower p st = b :: rest ∧
      IsLowerStack (b :: rest) ∧
      (∀ v ∈ b :: rest, v ∈ st) ∧
      (∀ e ∈ stackEdges (b :: rest), e ∈ stackEdges st) ∧
      (∀ bot, st.getLast? = some bot → (b :: rest).getLast? = some bot) ∧
      (∀ a tail, rest = a :: tail → 0 < orient a b p) ∧
      (∀ e ∈ stackEdges (b :: rest), 0 < orient e.1 e.2 p) ∧
      (∀ q ∈ processed, 0 ≤ orient b p q) := by
  induction st generalizing processed with
  | nil => exact absurd rfl hne
  | cons w tail ih =>
    cases tail with
    | nil =>
      -- Single element stack `[w]`: `popLower` does nothing
      refine ⟨w, [], rfl, trivial, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ _ h => (by cases h), fun _ h => (by cases h), ?_⟩
      intro q hq
      have hle1 : ptLe q w := hinv.head_max w [] rfl q hq
      have hle2 : ptLe w q := hinv.last_min w rfl q hq
      have heq : q = w := ptLe_antisymm hle1 hle2
      rw [heq]
      have := orient_self_left w p
      omega
    | cons u rest =>
      simp only [popLower]
      by_cases hpop : orient u w p ≤ 0
      · -- Pop `w` and recurse on `u :: rest` with `processed_u = processed` filtered to `ptLe · u`
        simp only [hpop, ↓reduceIte]
        have huw : ptLt u w := by
          cases rest with
          | nil => exact hinv.isLower
          | cons _ _ => exact hinv.isLower.1
        have hsub_st : IsLowerStack (u :: rest) := by
          cases rest with
          | nil => exact trivial
          | cons _ _ => exact hinv.isLower.2.2
        have hpw_st := isLowerStack_lex hinv.isLower
        have hpw_u := isLowerStack_lex hsub_st
        -- Construct a valid `StackInv` for `u :: rest` over `S_u = { q ∈ processed | ptLe q u }`
        -- We represent `S_u` by filtering `processed` via classical decidability or simply
        -- keeping `processed_u` as the list of elements of `processed` satisfying `ptLe · u`.
        have hdec : ∀ q : Pt, Decidable (ptLe q u) := fun q => by
          unfold ptLe; infer_instance
        let procU := processed.filter (fun q => @decide (ptLe q u) (hdec q))
        have hmem_procU : ∀ q, q ∈ procU ↔ q ∈ processed ∧ ptLe q u := by
          intro q
          simp [procU, List.mem_filter]
        have hu_mem : u ∈ procU := by
          rw [hmem_procU]
          exact ⟨hinv.sub u (List.mem_cons_of_mem w List.mem_cons_self), ptLe_refl u⟩
        have hinvU : StackInv procU (u :: rest) := by
          refine ⟨hsub_st, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv
            rw [hmem_procU]
            refine ⟨hinv.sub v (List.mem_cons_of_mem w hv), ?_⟩
            rcases List.mem_cons.mp hv with rfl | hrest
            · exact ptLe_refl _
            · exact ptLe_of_ptLt ((List.pairwise_cons.mp hpw_u).1 v hrest)
          · intro e he q hq
            have hq' := (hmem_procU q).mp hq
            exact hinv.edges_ge e (List.mem_cons_of_mem (u, w) he) q hq'.1
          · constructor
            · intro hnil
              rw [hnil] at hu_mem; cases hu_mem
            · intro h; cases h
          · intro h r heq q hq
            injection heq with hh
            rw [← hh]
            exact ((hmem_procU q).mp hq).2
          · intro bot hbot q hq
            have hbot' : (w :: u :: rest).getLast? = some bot := by
              simpa [List.getLast?_cons_cons] using hbot
            exact hinv.last_min bot hbot' q ((hmem_procU q).mp hq).1
        have hpU : ∀ q ∈ procU, ptLt q p := fun q hq => hp q ((hmem_procU q).mp hq).1
        have ⟨b, btail, hpop_eq, hlow_b, hsub_b, hedges_b, hlast_b, htop_b, hedges_p_b, hge_u⟩ :=
          ih procU hinvU (by simp) hpU
        refine ⟨b, btail, hpop_eq, hlow_b,
          fun v hv => List.mem_cons_of_mem w (hsub_b v hv),
          fun e he => List.mem_cons_of_mem (u, w) (hedges_b e he),
          fun bot hbot => hlast_b bot (by simpa [List.getLast?_cons_cons] using hbot),
          htop_b, hedges_p_b, ?_⟩
        -- Prove `0 ≤ orient b p q` for ALL `q ∈ processed`!
        have hbpu : 0 ≤ orient b p u := hge_u u hu_mem
        have hb_mem_u : b ∈ u :: rest := hsub_b b List.mem_cons_self
        have hbu_le : ptLe b u := by
          rcases List.mem_cons.mp hb_mem_u with rfl | hbrest
          · exact ptLe_refl _
          · exact ptLe_of_ptLt ((List.pairwise_cons.mp hpw_u).1 b hbrest)
        have hbpw : 0 ≤ orient b p w := by
          rcases List.mem_cons.mp hb_mem_u with rfl | hbrest
          · have hanti := orient_antisymm b w p
            omega
          · have hbuw : 0 < orient b u w := orient_below_top hinv.isLower b hbrest
            have h4 := orient_four_pt b u w p
            have ha1 := orient_antisymm b w p
            have ha2 := orient_antisymm b u p
            omega
        intro q hq
        by_cases hqu : ptLe q u
        · exact hge_u q ((hmem_procU q).mpr ⟨hq, hqu⟩)
        · have huq : ptLt u q := by
            unfold ptLe at hqu
            unfold ptLt
            omega
          have hqw : ptLe q w := hinv.head_max w (u :: rest) rfl q hq
          have hwp : ptLt w p := hp w (hinv.sub w List.mem_cons_self)
          have huwq : 0 ≤ orient u w q := hinv.edges_ge (u, w) List.mem_cons_self q hq
          exact orient_interp hbu_le huq hqw hwp hbpu hbpw huwq
      · -- Stop popping at `w :: u :: rest`: `orient u w p > 0`
        simp only [hpop, ↓reduceIte]
        have huwp : 0 < orient u w p := by omega
        have hwp : ptLt w p := hp w (hinv.sub w List.mem_cons_self)
        have huw : ptLt u w := by
          cases rest with
          | nil => exact hinv.isLower
          | cons _ _ => exact hinv.isLower.1
        refine ⟨w, u :: rest, rfl, hinv.isLower, fun _ h => h, fun _ h => h, fun _ h => h,
          ?_, orient_edges_of_top_left hinv.isLower hwp huwp, ?_⟩
        · intro a tl heq
          injection heq with ha
          rw [← ha]
          exact huwp
        · intro q hq
          have hqw : ptLe q w := hinv.head_max w (u :: rest) rfl q hq
          have huwq : 0 ≤ orient u w q := hinv.edges_ge (u, w) List.mem_cons_self q hq
          exact orient_right_ext huw hwp hqw huwp huwq

/-- Pushing a new strictly larger point `p` preserves `StackInv`. -/
private theorem stackInv_push {processed st : List Pt} {p : Pt}
    (hinv : StackInv processed st) (hp : ∀ q ∈ processed, ptLt q p) :
    StackInv (p :: processed) (pushLower st p) := by
  unfold pushLower
  cases st with
  | nil =>
    have hnil : processed = [] := hinv.nonempty_iff.mpr rfl
    subst hnil
    refine ⟨trivial, fun v hv => hv, fun _ h => (by cases h),
      ⟨fun h => (by cases h), fun h => (by cases h)⟩, ?_, ?_⟩
    · intro h r heq q hq
      injection heq with hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [← hh, hq]; exact ptLe_refl _
    · intro bot hbot q hq
      have hbot' : p = bot := Option.some.inj (by simpa [popLower, List.getLast?] using hbot)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [← hbot', hq]; exact ptLe_refl _
  | cons w tail =>
    have ⟨b, rest, hpop_eq, hlow_b, hsub_b, hedges_b, hlast_b, htop_b, hedges_p_b, hge_b⟩ :=
      popLower_spec (w :: tail) processed p hinv (by simp) hp
    rw [hpop_eq]
    have hb_mem : b ∈ processed := hinv.sub b (hsub_b b List.mem_cons_self)
    have hbp : ptLt b p := hp b hb_mem
    refine ⟨?_, ?_, ?_, ⟨fun h => (by cases h), fun h => (by cases h)⟩, ?_, ?_⟩
    · -- `IsLowerStack (p :: b :: rest)`
      cases rest with
      | nil => exact hbp
      | cons a tail' =>
        exact ⟨hbp, htop_b a tail' rfl, hlow_b⟩
    · -- `∀ v ∈ p :: b :: rest, v ∈ p :: processed`
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (hinv.sub v (hsub_b v hrest))
    · -- `∀ e ∈ stackEdges (p :: b :: rest), ∀ q ∈ p :: processed, 0 ≤ orient e.1 e.2 q`
      intro e he q hq
      rcases List.mem_cons.mp he with rfl | hold
      · rcases List.mem_cons.mp hq with rfl | hqproc
        · dsimp only; rw [orient_self_right]; omega
        · exact hge_b q hqproc
      · rcases List.mem_cons.mp hq with rfl | hqproc
        · exact Int.le_of_lt (hedges_p_b e hold)
        · exact hinv.edges_ge e (hedges_b e hold) q hqproc
    · -- `head_max`
      intro h r heq q hq
      injection heq with hh
      rw [← hh]
      rcases List.mem_cons.mp hq with rfl | hqproc
      · exact ptLe_refl _
      · exact ptLe_of_ptLt (hp q hqproc)
    · -- `last_min`
      intro bot hbot q hq
      have hbot_b : (b :: rest).getLast? = some bot := by
        simpa [List.getLast?_cons_cons] using hbot
      have hst_last : ∃ bot0, (w :: tail).getLast? = some bot0 := by
        cases h : (w :: tail).getLast? with
        | none =>
          have := List.getLast?_eq_none_iff.mp h
          cases this
        | some bot0 => exact ⟨bot0, rfl⟩
      rcases hst_last with ⟨bot0, hbot0⟩
      have hbot_eq : bot0 = bot := by
        have h1 := hlast_b bot0 hbot0
        rw [hbot_b] at h1
        exact (Option.some.inj h1).symm
      subst hbot_eq
      rcases List.mem_cons.mp hq with rfl | hqproc
      · have hbot_mem : bot0 ∈ processed := by
          have : bot0 ∈ w :: tail := List.mem_of_getLast? hbot0
          exact hinv.sub bot0 this
        exact ptLe_of_ptLt (hp bot0 hbot_mem)
      · exact hinv.last_min bot0 hbot0 q hqproc

private theorem buildLowerStack_inv (remaining processed st : List Pt)
    (hsort : remaining.Pairwise ptLt)
    (hcross : ∀ q ∈ processed, ∀ p ∈ remaining, ptLt q p)
    (hinv : StackInv processed st) :
    ∃ allPts : List Pt,
      (∀ q, q ∈ allPts ↔ q ∈ processed ∨ q ∈ remaining) ∧
      StackInv allPts (buildLowerStack st remaining) := by
  induction remaining generalizing processed st with
  | nil =>
    exact ⟨processed, fun q => by simp, hinv⟩
  | cons p rest ih =>
    simp only [buildLowerStack]
    rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨hp_rest, hsort_rest⟩
    have hp_proc : ∀ q ∈ processed, ptLt q p :=
      fun q hq => hcross q hq p List.mem_cons_self
    have hinv' := stackInv_push hinv hp_proc
    have hcross' : ∀ q ∈ p :: processed, ∀ r ∈ rest, ptLt q r := by
      intro q hq r hr
      rcases List.mem_cons.mp hq with rfl | hqp
      · exact hp_rest r hr
      · exact hcross q hqp r (List.mem_cons_of_mem p hr)
    have ⟨allPts, hall, hinv_final⟩ := ih (p :: processed) (pushLower st p) hsort_rest hcross' hinv'
    refine ⟨allPts, fun q => ?_, hinv_final⟩
    rw [hall q]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | (rfl | h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h

/-! ### Part 2 & 3: Convexity Invariant & Envelope Containment -/

/-- **Convexity Invariant (Andrew 1979):**
    For any strictly lexicographically sorted list of 2D points `pts`,
    `buildLowerHull pts` produces a strictly left-turning lower chain whose
    vertices are a subset of `pts`. -/
theorem buildLowerHull_isLowerChain (pts : List Pt) (hsort : pts.Pairwise ptLt) :
    IsLowerChain (buildLowerHull pts) ∧ ∀ v ∈ buildLowerHull pts, v ∈ pts := by
  have ⟨allPts, hall, hinv⟩ :=
    buildLowerStack_inv pts [] [] hsort (fun _ h => by cases h) stackInv_nil
  constructor
  · exact isLowerChain_reverse_of_isLowerStack hinv.isLower
  · intro v hv
    unfold buildLowerHull at hv
    rw [List.mem_reverse] at hv
    have := (hall v).mp (hinv.sub v hv)
    rcases this with hnil | hpts
    · cases hnil
    · exact hpts

/-- **Envelope Containment Theorem (Andrew 1979):**
    For any strictly lexicographically sorted list of 2D points `pts`,
    every input point `p ∈ pts` lies on or above every consecutive directed edge `(u, v)`
    of the constructed lower hull: `orient u v p ≥ 0`. -/
theorem buildLowerHull_envelope_containment (pts : List Pt) (hsort : pts.Pairwise ptLt) :
    ∀ e ∈ chainEdges (buildLowerHull pts), ∀ p ∈ pts, 0 ≤ orient e.1 e.2 p := by
  have ⟨allPts, hall, hinv⟩ :=
    buildLowerStack_inv pts [] [] hsort (fun _ h => by cases h) stackInv_nil
  intro e he p hp
  unfold buildLowerHull at he
  rw [mem_chainEdges_reverse] at he
  exact hinv.edges_ge e he p ((hall p).mpr (Or.inr hp))

end Algorithms.ConvexHullMonotoneChain

#print axioms Algorithms.ConvexHullMonotoneChain.orient_antisymm
#print axioms Algorithms.ConvexHullMonotoneChain.orient_cyclic
#print axioms Algorithms.ConvexHullMonotoneChain.orient_translate
#print axioms Algorithms.ConvexHullMonotoneChain.buildLowerHull_isLowerChain
#print axioms Algorithms.ConvexHullMonotoneChain.buildLowerHull_envelope_containment
