# Rado–Edmonds Matroid Greedy Theorem

## Historical Context

In 1935, Hassler Whitney introduced **matroids** to abstract linear independence in vector spaces and cycle-freeness in graphs. In 1957, Richard Rado (*Note on Independence Functions*, Proceedings of the London Mathematical Society, s3-7(1), pp. 300–320) proved that the greedy algorithm finds a maximum-weight independent set in every matroid; in 1971, Jack Edmonds (*Matroids and the Greedy Algorithm*, Mathematical Programming, Vol. 1, pp. 127–136) established the full characterization — showing that matroids are *precisely* the hereditary set systems for which the greedy algorithm is optimal for every non-negative weight function. This unified Kruskal's minimum spanning tree algorithm, maximum-weight linear bases, and transversal optimization under a single algebraic framework.

## Theorem Statement

Let $E = \mathrm{Fin}\; n$ and represent subsets as characteristic functions `FinSet n := Fin n → Bool`. A **finite matroid** `M : Matroid n` consists of an independence oracle `indep : FinSet n → Bool` satisfying:
1. *(Non-emptiness)* `M.indep emptySet = true`.
2. *(Hereditary)* If $A \subseteq B$ and `M.indep B = true`, then `M.indep A = true`.
3. *(Augmentation / Exchange)* If `M.indep A = true`, `M.indep B = true`, and $|A| < |B|$, then there exists $e \in B \setminus A$ such that `M.indep (addElem e A) = true`.

Given a weight function `w : Fin n → Nat`, the **Rado–Edmonds greedy algorithm** (`greedy M w`) sorts `List.finRange n` in non-increasing order of `w` (`L = sortDesc w (List.finRange n)`) and scans $e \in L$, adding $e$ to the current set $S$ whenever `M.indep (addElem e S) = true`.

**Theorem (Rado–Edmonds Matroid Greedy Theorem, Rado 1957, Edmonds 1971).** For every finite matroid `M : Matroid n` and weight function `w : Fin n → Nat`, let $G = \mathrm{greedy}(M, w)$. Then:
1. *(Independence)* `M.indep G = true`.
2. *(Maximality / Basis)* For every $e \in \mathrm{Fin}\; n$ with $e \notin G$, `M.indep (addElem e G) = false`, and consequently $|I| \le |G|$ for every independent set $I$.
3. *(Maximum Total Weight)* For every independent set $I$,
   $$\sum_{e \in I} w(e) \le \sum_{e \in G} w(e).$$

## Proof Overview

1. **Independence & Local Maximality (`greedyPass_indep`, `greedyPass_maximal_on`):** By induction on the greedy pass, `G` stays independent. If an element $e \in L$ is rejected when the current set is $S_e \subseteq G$, then $S_e \cup \{e\}$ is dependent; by the contrapositive of the hereditary axiom, $G \cup \{e\}$ is also dependent. Together with `M.augment`, this implies $|I| \le |G|$ for every independent set $I$.
2. **Prefix Rank Dominance (`greedy_prefix_dominance`):** Let $P = L.\mathrm{take}\; k$ be any prefix of the weight-sorted enumeration $L$. Because $L$ has no duplicates, `G` agrees on $P$ with $G_P = \mathrm{greedyPass}(M, P, \emptyset)$, and $G_P$ is maximal inside $P$. Meanwhile $I \cap P$ is independent by heredity. If $|I \cap P| > |G_P|$, then `M.augment` would produce $e \in (I \cap P) \setminus G_P \subseteq P \setminus G_P$ with $G_P \cup \{e\}$ independent, contradicting maximality of $G_P$ on $P$. Hence $|I \cap P| \le |G \cap P|$ for all $k \le n$.
3. **Abel Summation / Majorization (`abel_summation`):** For any non-increasing weight list $L = \mathrm{init} \mathbin{+\!+} [\mathrm{last}]$ with $|I \cap L.\mathrm{take}\; k| \le |G \cap L.\mathrm{take}\; k|$ for all $k$, shifting weights by $w'(x) = w(x) - w(\mathrm{last})$ gives
   $$\mathrm{weightOn}(w, S, L) = \mathrm{weightOn}(w', S, \mathrm{init}) + w(\mathrm{last}) \cdot \mathrm{countOn}(S, L).$$
   By induction on $|L|$ applied to $(\mathrm{init}, w')$ together with $\mathrm{countOn}(I, L) \le \mathrm{countOn}(G, L)$, we obtain $\mathrm{weightOn}(w, I, L) \le \mathrm{weightOn}(w, G, L)$, hence $\mathrm{totalWeight}(w, I) \le \mathrm{totalWeight}(w, G)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.MatroidGreedyTheorem`) |
|---|---|
| Finite subsets & cardinality on `Fin n` | `FinSet`, `emptySet`, `addElem`, `restrict`, `card` |
| Finite matroid axioms | `Matroid` (`empty_indep`, `hereditary`, `augment`) |
| Weight-descending sort | `SortedDesc`, `sortDesc`, `sortDesc_sorted`, `sortDesc_nodup` |
| Greedy algorithm | `greedyPass`, `greedy` |
| Local maximality of greedy pass | `greedyPass_maximal_on` |
| Prefix rank dominance lemma | `greedy_prefix_dominance` |
| Abel summation / majorization lemma | `abel_summation` |
| Rado–Edmonds Matroid Greedy Theorem | `matroid_greedy_optimal` |
