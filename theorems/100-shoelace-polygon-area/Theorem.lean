/-
  Theorem 100: Shoelace Formula & 2D Polygon Signed Area
  (Meister 1769, Gauss 1795)

  Pure Lean 4 (zero external dependencies, zero sorry).
  Formalizes 2D integer polygons `List (Int × Int)`, twice signed triangle area
  `cross a b := a.1 * b.2 - a.2 * b.1`, orientation determinant `orient a b c`,
  and the cyclic Shoelace sum `shoelace2 poly`.
  Proves:
    1. Translation Invariance: `shoelace2 (poly.map (translate t)) = shoelace2 poly`.
    2. Orientation Reversal: `shoelace2 poly.reverse = -shoelace2 poly`.
    3. Triangle Formula: `shoelace2 [a, b, c] = orient a b c`.
    4. Chord-Splitting / Triangulation Additivity:
       `shoelace2 (u :: mid₁ ++ v :: mid₂) = shoelace2 (u :: mid₁ ++ [v]) + shoelace2 (v :: mid₂ ++ [u])`.
-/

namespace Algorithms.ShoelaceArea

/-- A 2D lattice point. -/
abbrev Point := Int × Int

/-- Point translation by vector `t`. -/
def translate (t p : Point) : Point :=
  (p.1 + t.1, p.2 + t.2)

/-- 2D cross product `a × b = a.x * b.y - a.y * b.x` (twice signed area of triangle `(0, a, b)`). -/
def cross (a b : Point) : Int :=
  a.1 * b.2 - a.2 * b.1

/-- Orientation determinant (twice signed area of triangle `(a, b, c)`). -/
def orient (a b c : Point) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Sum of `cross p_i p_{i+1}` along consecutive edges of an open polygonal chain. -/
def chainSum : List Point → Int
  | [] => 0
  | [_] => 0
  | p :: q :: rest => cross p q + chainSum (q :: rest)

/-- Cyclic Shoelace sum (twice the signed area of a 2D polygon). -/
def shoelace2 : List Point → Int
  | [] => 0
  | p :: rest => chainSum ((p :: rest) ++ [p])

theorem cross_antisymm (a b : Point) : cross b a = -cross a b := by
  unfold cross
  have h1 : b.1 * a.2 = a.2 * b.1 := Int.mul_comm b.1 a.2
  have h2 : b.2 * a.1 = a.1 * b.2 := Int.mul_comm b.2 a.1
  omega

theorem cross_self (a : Point) : cross a a = 0 := by
  unfold cross
  have h : a.1 * a.2 = a.2 * a.1 := Int.mul_comm a.1 a.2
  omega

/-- Exact telescoping identity for `cross` under translation by `t`. -/
theorem cross_translate (t a b : Point) :
    cross (translate t a) (translate t b) = cross a b + cross t b - cross t a := by
  unfold cross translate
  dsimp only
  have h1 : (a.1 + t.1) * (b.2 + t.2) = a.1 * b.2 + a.1 * t.2 + t.1 * b.2 + t.1 * t.2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a.2 + t.2) * (b.1 + t.1) = a.2 * b.1 + a.2 * t.1 + t.2 * b.1 + t.2 * t.1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h3 : a.1 * t.2 = t.2 * a.1 := Int.mul_comm a.1 t.2
  have h4 : a.2 * t.1 = t.1 * a.2 := Int.mul_comm a.2 t.1
  have h5 : t.1 * t.2 = t.2 * t.1 := Int.mul_comm t.1 t.2
  omega

/-- Splitting a chain sum at an interior vertex `p`. -/
theorem chainSum_append (xs ys : List Point) (p : Point) :
    chainSum (xs ++ p :: ys) = chainSum (xs ++ [p]) + chainSum (p :: ys) := by
  induction xs with
  | nil =>
    simp [chainSum]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, chainSum]
      omega
    | cons b bs =>
      simp only [List.cons_append, chainSum] at ih ⊢
      rw [ih]
      omega

/-- Appending a single edge to the end of a non-empty chain. -/
theorem chainSum_append_singleton (xs : List Point) (p q : Point) :
    chainSum (xs ++ [p, q]) = chainSum (xs ++ [p]) + cross p q := by
  have h := chainSum_append xs [q] p
  simp only [chainSum, Int.add_zero] at h
  exact h

/-- Helper: last element of a non-empty list `p :: xs`. -/
def lastPoint (p : Point) : List Point → Point
  | [] => p
  | q :: rest => lastPoint q rest

theorem lastPoint_append_singleton (p q : Point) (xs : List Point) :
    lastPoint p (xs ++ [q]) = q := by
  induction xs generalizing p with
  | nil => rfl
  | cons a rest ih => exact ih a

/-- Telescoping of `chainSum` under uniform translation by `t`. -/
theorem chainSum_translate (t : Point) (p : Point) (xs : List Point) :
    chainSum ((p :: xs).map (translate t)) =
      chainSum (p :: xs) + cross t (lastPoint p xs) - cross t p := by
  induction xs generalizing p with
  | nil =>
    simp [List.map, chainSum, lastPoint]
  | cons q rest ih =>
    simp only [List.map, chainSum, lastPoint] at ih ⊢
    rw [ih q, cross_translate t p q]
    omega

/-- Theorem 1 (Translation Invariance): translating all vertices of a polygon by `t`
    leaves its signed area invariant. -/
theorem shoelace2_translate (t : Point) (poly : List Point) :
    shoelace2 (poly.map (translate t)) = shoelace2 poly := by
  cases poly with
  | nil => rfl
  | cons p rest =>
    simp only [List.map, shoelace2]
    have hmap : (translate t p :: rest.map (translate t)) ++ [translate t p] =
        ((p :: rest) ++ [p]).map (translate t) := by
      simp [List.map_append]
    rw [hmap]
    simp only [List.cons_append]
    rw [chainSum_translate t p (rest ++ [p]), lastPoint_append_singleton p p rest]
    omega

/-- Reversing an open chain negates its chain sum. -/
theorem chainSum_reverse (xs : List Point) :
    chainSum xs.reverse = -chainSum xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => simp [chainSum]
    | cons q bs =>
      have hrev : (p :: q :: bs).reverse = bs.reverse ++ [q, p] := by
        simp [List.reverse_cons, List.append_assoc]
      have hrev_tail : (q :: bs).reverse = bs.reverse ++ [q] := by
        simp [List.reverse_cons]
      rw [hrev, chainSum_append_singleton, ← hrev_tail, ih]
      simp only [chainSum]
      have hanti := cross_antisymm p q
      omega

/-- Cyclic shift invariance of `shoelace2`: moving the last vertex to the front
    preserves signed area. -/
theorem shoelace2_cyclic_shift (p : Point) (xs : List Point) :
    shoelace2 (xs ++ [p]) = shoelace2 (p :: xs) := by
  cases xs with
  | nil => rfl
  | cons q ys =>
    simp only [List.cons_append, shoelace2]
    have h1 : q :: (ys ++ [p] ++ [q]) = (q :: ys) ++ [p, q] := by
      simp [List.append_assoc]
    have h2 : p :: q :: (ys ++ [p]) = p :: ((q :: ys) ++ [p]) := by
      simp [List.cons_append]
    rw [h1, chainSum_append_singleton, h2]
    simp only [List.cons_append, chainSum]
    omega

/-- Theorem 2 (Orientation Reversal): reversing the vertex order of a polygon
    negates its signed area. -/
theorem shoelace2_reverse (poly : List Point) :
    shoelace2 poly.reverse = -shoelace2 poly := by
  cases poly with
  | nil => rfl
  | cons p rest =>
    rw [List.reverse_cons, shoelace2_cyclic_shift p rest.reverse]
    simp only [shoelace2]
    have hrev : (p :: rest.reverse) ++ [p] = ((p :: rest) ++ [p]).reverse := by
      simp [List.reverse_append, List.reverse_cons]
    rw [hrev, chainSum_reverse]

/-- Theorem 3 (Triangle Formula): the Shoelace sum of a triangle `[a, b, c]` equals
    the 2D orientation determinant `orient a b c`. -/
theorem shoelace2_triangle (a b c : Point) :
    shoelace2 [a, b, c] = orient a b c := by
  simp only [shoelace2, List.cons_append, List.nil_append, chainSum, cross, orient]
  have h1 : (b.1 - a.1) * (c.2 - a.2) = b.1 * c.2 - b.1 * a.2 - a.1 * c.2 + a.1 * a.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (b.2 - a.2) * (c.1 - a.1) = b.2 * c.1 - b.2 * a.1 - a.2 * c.1 + a.2 * a.1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h3 : a.1 * b.2 = b.2 * a.1 := Int.mul_comm a.1 b.2
  have h4 : a.2 * b.1 = b.1 * a.2 := Int.mul_comm a.2 b.1
  have h5 : c.1 * a.2 = a.2 * c.1 := Int.mul_comm c.1 a.2
  have h6 : c.2 * a.1 = a.1 * c.2 := Int.mul_comm c.2 a.1
  have h7 : a.1 * a.2 = a.2 * a.1 := Int.mul_comm a.1 a.2
  omega

/-- Theorem 4 (Chord-Splitting / Triangulation Additivity):
    Splitting a polygon `u :: mid₁ ++ v :: mid₂` along a chord `(u, v)` into
    `left = u :: mid₁ ++ [v]` and `right = v :: mid₂ ++ [u]` preserves total signed area. -/
theorem shoelace2_chord_split (u v : Point) (mid₁ mid₂ : List Point) :
    shoelace2 (u :: mid₁ ++ v :: mid₂) =
      shoelace2 (u :: mid₁ ++ [v]) + shoelace2 (v :: mid₂ ++ [u]) := by
  simp only [List.cons_append, shoelace2]
  have hlhs : u :: (mid₁ ++ v :: mid₂ ++ [u]) = (u :: mid₁) ++ v :: (mid₂ ++ [u]) := by
    simp [List.append_assoc]
  have hleft : u :: (mid₁ ++ [v] ++ [u]) = (u :: mid₁) ++ [v, u] := by
    simp [List.append_assoc]
  have hright : v :: (mid₂ ++ [u] ++ [v]) = (v :: mid₂) ++ [u, v] := by
    simp [List.append_assoc]
  rw [hlhs, chainSum_append, hleft, chainSum_append_singleton,
      hright, chainSum_append_singleton]
  have hanti := cross_antisymm u v
  simp only [List.cons_append]
  omega

#print axioms shoelace2_translate
#print axioms shoelace2_reverse
#print axioms shoelace2_triangle
#print axioms shoelace2_chord_split

end Algorithms.ShoelaceArea
