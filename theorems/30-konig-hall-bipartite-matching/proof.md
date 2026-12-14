# Hall's Marriage Theorem & König's Minimax Theorem

## Historical Context

Dénes König (1931) proved that in every finite bipartite graph, the maximum cardinality of a matching equals the minimum cardinality of a vertex cover—a cornerstone of combinatorial optimization and linear programming duality. Philip Hall (1935) independently proved the Marriage Theorem, giving a necessary and sufficient neighborhood-expansion condition for the existence of a left-perfect matching (a system of distinct representatives). Together with Claude Berge's (1957) augmenting-path characterization, these theorems form the theoretical foundation of bipartite matching algorithms (Hungarian, Hopcroft–Karp).

## Theorem Statement

Let $G = (L \cup R, E)$ be a finite bipartite graph on $L = \mathrm{Fin}\; m$ and $R = \mathrm{Fin}\; n$ with decidable adjacency `G.adj : Fin m → Fin n → Bool`.
- A **matching** `M : Matching G` is a partial injection `M.mateL : Fin m → Option (Fin n)` using only edges of `G`, with size `M.size := |{u : M.mateL u ≠ none}|`. `M.CoversLeft` means every $u \in L$ is matched.
- A **vertex cover** `C : VertexCover G` is a pair `(C.L, C.R)` such that every edge $(u, v) \in E$ has `C.L u = true ∨ C.R v = true`, with size `C.size := |C.L| + |C.R|`.
- The **neighborhood** `neighborhood G S` of $S \subseteq L$ is $N(S) = \{v \in R : \exists u \in S,\; (u, v) \in E\}$.

**Theorem (König 1931, Hall 1935).**
1. **Weak Duality (`weak_duality`):** For every matching `M` and vertex cover `C`, `M.size ≤ C.size`.
2. **Berge's Augmenting Path Lemma (`berge_augment`):** If an $M$-alternating path from an unmatched left vertex reaches an unmatched right vertex, then there exists a matching `M'` with `M'.size = M.size + 1`.
3. **König's Minimax Theorem (`konig_theorem`):** There exist a matching `M` and a vertex cover `C` of `G` with `M.size = C.size`.
4. **Hall's Marriage Theorem (`hall_marriage_theorem`):**
   $$(\exists M : \mathrm{Matching}\; G,\; M.\mathrm{CoversLeft}) \iff (\forall S : \mathrm{Fin}\; m \to \mathrm{Bool},\; |S| \le |N(S)|).$$

## Proof Overview

1. **Finite-Set Cardinality & Injection Principle (`cardFin_erase`, `cardFin_le_of_inj`):**
   Cardinality `cardFin` on `Fin k` is defined via `countBelow`. Removing a single true element decreases cardinality by 1, yielding the Injection Counting Principle: any map injective on $P$ into $Q$ proves $|P| \le |Q|$.

2. **Weak Duality (`weak_duality`):**
   Partition the matched left vertices into those in `C.L` (at most $|C.L|$) and those outside `C.L`. For each matched $u \notin C.L$, its mate $v = M(u)$ must lie in `C.R` to cover edge $(u, v)$; injectivity of $M$ gives at most $|C.R|$ such vertices. Hence $|M| \le |C.L| + |C.R| = |C|$.

3. **Berge's Augmenting Path Lemma (`berge_augment_aux`, `berge_augment`):**
   Define $k$-step alternating reachability `AltReachLK M k u` from unmatched left vertices. By strong induction on the **minimum** step count $k$ of an augmenting path reaching an unmatched right vertex $v$:
   - For $k = 0$: match $u$ directly to $v$, increasing $|M|$ by $1$.
   - For $k + 1$: let $u_{\text{prev}} \to v_{\text{mid}} \stackrel{M}{\leftarrow} u \to v$ be the final two edges. Reassigning $u$ from $v_{\text{mid}}$ to $v$ yields a matching $M_1$ of equal size in which $v_{\text{mid}}$ is now unmatched; minimality of $k + 1$ guarantees $u$ does not appear on the prefix $u_0 \leadsto_k u_{\text{prev}}$, so the prefix remains a valid $M_1$-alternating path of length $k$ to $v_{\text{mid}}$. Applying the inductive hypothesis to $M_1$ produces $M'$ with $|M'| = |M_1| + 1 = |M| + 1$.

4. **König's Alternating-Tree Cut (`konigCover`, `konig_theorem`):**
   Pick a maximum matching $M$ (`exists_max_matching`), and let $Z_L = \mathrm{AltReachL}(M)$, $Z_R = \mathrm{AltReachR}(M)$. Define $C.L = L \setminus Z_L$ and $C.R = Z_R$. Every edge $(u, v)$ with $u \in Z_L$ puts $v \in Z_R = C.R$, so $C$ is a valid vertex cover. Every $u \in C.L$ is matched (unmatched vertices lie in $Z_L$), and every $v \in C.R$ is matched (by maximality of $M$ and `berge_augment`) to a left vertex in $Z_L = L \setminus C.L$. Thus $|C.L| + |C.R| \le |M|$, and weak duality gives $|M| = |C|$.

5. **Hall's Marriage Theorem (`hall_marriage_theorem`):**
   Necessity follows directly from `cardFin_le_of_inj` applied to a left-perfect matching $M$. For sufficiency, apply König's Theorem to obtain $M, C$ with $|M| = |C.L| + |C.R|$, and set $S = L \setminus C.L$. Since $C$ covers all edges out of $S$, $N(S) \subseteq C.R$, so $|S| \le |N(S)| \le |C.R|$ by Hall's condition; hence $m = |C.L| + |S| \le |C.L| + |C.R| = |M| \le m$, forcing $|M| = m$ (`M.CoversLeft`).

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Finite-set cardinality & injection principle | `Algorithms.KonigHall.cardFin`, `cardFin_le_of_inj` |
| Bipartite graph, matching, vertex cover, neighborhood | `BipartiteGraph`, `Matching`, `VertexCover`, `neighborhood` |
| Weak duality ($\|M\| \le \|C\|$) | `Algorithms.KonigHall.weak_duality` |
| Alternating reachability & Berge augmentation | `AltReachLK`, `AltReachL`, `AltReachR`, `berge_augment` |
| Alternating-tree cut & König's Minimax Theorem | `konigCover`, `konig_theorem` |
| Hall's condition & Hall's Marriage Theorem | `HallCondition`, `hall_marriage_theorem` |
