# Disjoint-Set Union (Union-Find): Equivalence Invariant & Union-by-Rank Height Bound

## Historical Context

The Disjoint-Set Union (Union-Find) data structure was introduced by Bernard A. Galler and Michael J. Fischer in 1964 (*"An Improved Equivalence Algorithm"*, *Communications of the ACM*) to maintain a partition of a finite set under dynamic union and representative-lookup queries. In 1975, Robert E. Tarjan (*"Efficiency of a Good But Not Linear Set Union Algorithm"*, *Journal of the ACM*) established the tight complexity analysis of union-by-rank and path compression, showing that union-by-rank alone guarantees $O(\log n)$ tree height and worst-case $O(\log n)$ per `find` operation, and combined with path compression achieves $O(\alpha(n))$ amortized time per operation.

## Theorem Statement

Let `DSU n` represent a parent-pointer forest on `Fin n` with fields `parent : Fin n → Fin n` and `rank : Fin n → Nat`. Define:
- `IsRoot d x := d.parent x = x`,
- `RankMono d := ∀ x, d.parent x ≠ x → d.rank x < d.rank (d.parent x)`,
- `Reachable d x y` as the reflexive-transitive closure of `parent`,
- `subtreeSize d u` as the number of nodes `x : Fin n` reaching `u`,
- `SubtreeBound d := ∀ u, 2 ^ (d.rank u) ≤ subtreeSize d u`,
- `Valid d := RankMono d ∧ SubtreeBound d`,
- `find d x` as fuel-`n` root finding, `SameSet d x y := find d x = find d y`, and `unionByRank d x y` as union by rank.

Then:
1. **Initial Forest (`init_valid`):** `Valid (init n)`.
2. **Root Finding (`find_isRoot`, `find_reachable`, `find_eq_of_reachable_root`):**
   If `Valid d`, then for every `x : Fin n`, `find d x` terminates within `n` steps, reaches a root (`IsRoot d (find d x)`), satisfies `Reachable d x (find d x)`, and is the unique root reachable from `x`.
3. **Invariant Preservation (`unionByRank_valid`):**
   If `Valid d`, then `Valid (unionByRank d x y)` for all `x, y : Fin n`.
4. **Exact Equivalence Class Merging (`unionByRank_sameSet`):**
   If `Valid d`, then for all `x, y, u, v : Fin n`,
   $$\mathrm{SameSet}(\mathrm{unionByRank}(d, x, y), u, v) \iff \mathrm{SameSet}(d, u, v) \lor (\mathrm{SameSet}(d, u, x) \land \mathrm{SameSet}(d, v, y)) \lor (\mathrm{SameSet}(d, u, y) \land \mathrm{SameSet}(d, v, x)).$$
5. **Exponential Subtree Size & $O(\log n)$ Height Bound (`rank_pow_le_n`):**
   If `Valid d`, then for every `u : Fin n`,
   $$2^{\mathrm{rank}(u)} \le \mathrm{subtreeSize}(d, u) \le n,$$
   establishing $\mathrm{rank}(u) \le \lfloor \log_2 n \rfloor$ and therefore $O(\log n)$ tree height.

## Proof Overview

- **Termination & Uniqueness of `find`:** Because $k < 2^k$ for all $k \in \mathbb{N}$ and `SubtreeBound` gives $2^{\mathrm{rank}(u)} \le \mathrm{subtreeSize}(d, u) \le n$, every node satisfies $\mathrm{rank}(u) < n$. By `RankMono`, each non-root step strictly increases rank, so induction on `fuel` with invariant $n \le \mathrm{rank}(x) + \mathrm{fuel}$ proves that `findAux d n x` reaches the unique root of `x`'s component.
- **Root-Linking Helper (`linkRoots`):** Linking a root $a$ under a distinct root $b$ (with optional rank increment when $\mathrm{rank}(a) = \mathrm{rank}(b)$) preserves `RankMono` and never breaks any existing ancestor path, so every node's subtree size is monotonically non-decreasing. When $\mathrm{rank}(a) = \mathrm{rank}(b) = r$, the subtrees of $a$ and $b$ are disjoint (since each node reaches a unique root) and both merge into $b$'s new subtree, giving
  $$\mathrm{subtreeSize}(d', b) \ge \mathrm{subtreeSize}(d, a) + \mathrm{subtreeSize}(d, b) \ge 2^r + 2^r = 2^{r+1}.$$
- **Equivalence Classes:** Under `linkRoots d a b inc`, `find d' z` equals `b` whenever `find d z = a` and equals `find d z` otherwise, directly yielding the exact equivalence-class merging formula `unionByRank_sameSet`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.UnionFindDisjointSets`) |
|---|---|
| Forest structure & initialization | `DSU`, `init`, `init_valid` |
| Root, reachability & subtree size | `IsRoot`, `Reachable`, `reachesBool`, `subtreeSize` |
| Rank monotonicity & subtree bound | `RankMono`, `RankBounded`, `SubtreeBound`, `Valid` |
| Root finding & equivalence relation | `findAux`, `find`, `SameSet` |
| Union by rank | `unionByRank` |
| `find` correctness | `find_isRoot`, `find_reachable`, `find_eq_of_reachable_root` |
| `unionByRank` correctness | `unionByRank_valid`, `unionByRank_sameSet` |
| Exponential size / $O(\log n)$ bound | `subtreeSize_le_n`, `rank_pow_le_n` |
