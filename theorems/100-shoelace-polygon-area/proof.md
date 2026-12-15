# Shoelace Formula & 2D Polygon Signed Area

## Historical Context

The **Shoelace Formula** (also known as the **Surveyor's Formula** or **Gauss's Area Formula**), first described by Albrecht Ludwig Friedrich Meister in 1769 and rediscovered by Carl Friedrich Gauss in 1795, computes twice the signed area of any 2D polygon $P = [p_0, p_1, \dots, p_{n-1}]$ as a single cyclic sum of 2D cross products:
$$2A(P) = \sum_{i=0}^{n-1} (x_i y_{i+1} - y_i x_{i+1}) \qquad (p_n = p_0).$$
It is one of the fundamental primitives of computational geometry, providing an exact $O(n)$ integer algorithm for polygon area and orientation without division or floating-point rounding.

## Theorem Statement

Let `Point := Int × Int`, `cross a b := a.1 * b.2 - a.2 * b.1`, and `orient a b c := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)`. Define the open-chain sum `chainSum` over consecutive edges and the cyclic Shoelace sum `shoelace2`:
- `shoelace2 [] = 0`,
- `shoelace2 (p :: rest) = chainSum ((p :: rest) ++ [p])`.

**Theorem (Shoelace Formula & Signed Area Properties).** For all lattice points and polygons:
1. *(Translation Invariance, `shoelace2_translate`)* For every translation vector $t \in \mathbb{Z}^2$ and polygon `poly`,
   $$\mathrm{shoelace2}(\mathrm{poly.map}(\mathrm{translate}\ t)) = \mathrm{shoelace2}(\mathrm{poly}).$$
2. *(Orientation Reversal, `shoelace2_reverse`)* For every polygon `poly`,
   $$\mathrm{shoelace2}(\mathrm{poly.reverse}) = -\mathrm{shoelace2}(\mathrm{poly}).$$
3. *(Triangle Formula, `shoelace2_triangle`)* For any three points $a, b, c \in \mathbb{Z}^2$,
   $$\mathrm{shoelace2}([a, b, c]) = \mathrm{orient}(a, b, c).$$
4. *(Chord-Splitting / Triangulation Additivity, `shoelace2_chord_split`)* For any vertices $u, v$ and vertex lists $\mathrm{mid}_1, \mathrm{mid}_2$,
   $$\mathrm{shoelace2}(u :: \mathrm{mid}_1 \mathbin{+\!+} v :: \mathrm{mid}_2) = \mathrm{shoelace2}(u :: \mathrm{mid}_1 \mathbin{+\!+} [v]) + \mathrm{shoelace2}(v :: \mathrm{mid}_2 \mathbin{+\!+} [u]).$$

## Proof Overview

1. **Cross Product Identities (`cross_antisymm`, `cross_self`, `cross_translate`):** Exact integer ring algebra yields `cross b a = -cross a b`, `cross a a = 0`, and the telescoping translation identity
   $$\mathrm{cross}(a + t, b + t) = \mathrm{cross}(a, b) + \mathrm{cross}(t, b) - \mathrm{cross}(t, a).$$
2. **Translation Invariance (`chainSum_translate`, `shoelace2_translate`):** Inducting along an open chain `p :: xs` telescopes the intermediate `cross t _` terms, leaving `chainSum (p :: xs) + cross t (lastPoint p xs) - cross t p`. For a closed polygon `(p :: rest) ++ [p]`, `lastPoint p (rest ++ [p]) = p`, so the boundary terms cancel identically.
3. **Orientation Reversal (`chainSum_reverse`, `shoelace2_cyclic_shift`, `shoelace2_reverse`):** Reversing an open chain reverses every directed edge and negates each cross product (`chainSum xs.reverse = -chainSum xs`). Combining this with cyclic shift invariance `shoelace2 (xs ++ [p]) = shoelace2 (p :: xs)` gives `shoelace2 poly.reverse = -shoelace2 poly`.
4. **Triangle Formula (`shoelace2_triangle`):** Expanding `cross a b + cross b c + cross c a` and `(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)` verifies equality directly by integer commutativity and distributivity.
5. **Chord-Splitting Additivity (`chainSum_append`, `chainSum_append_singleton`, `shoelace2_chord_split`):** Splitting the closed chain at $v$ decomposes `shoelace2 (u :: mid₁ ++ v :: mid₂)` into the two open paths from $u$ to $v$ and from $v$ to $u$. Closing each sub-polygon introduces the opposite chord terms `cross v u` and `cross u v`, which sum to zero by `cross_antisymm`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.ShoelaceArea`) |
|---|---|
| 2D lattice point & translation | `Point`, `translate` |
| 2D cross product & orientation determinant | `cross`, `orient`, `cross_antisymm`, `cross_self`, `cross_translate` |
| Open-chain sum & cyclic Shoelace sum | `chainSum`, `shoelace2`, `chainSum_append`, `chainSum_append_singleton` |
| Chain translation, reversal, cyclic shift | `lastPoint`, `chainSum_translate`, `chainSum_reverse`, `shoelace2_cyclic_shift` |
| (1) Translation Invariance | `shoelace2_translate` |
| (2) Orientation Reversal | `shoelace2_reverse` |
| (3) Triangle Formula | `shoelace2_triangle` |
| (4) Chord-Splitting / Triangulation Additivity | `shoelace2_chord_split` |
