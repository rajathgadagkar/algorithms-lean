# Minimax Game Trees & Alpha-Beta Pruning Equivalence

## Historical Context

The **Minimax** algorithm models optimal play in finite two-player, zero-sum, perfect-information games (von Neumann 1928; Shannon 1950). Evaluating an entire game tree of branching factor $b$ and depth $d$ requires visiting $O(b^d)$ leaves. **Alpha-Beta pruning**, invented in the late 1950s (McCarthy, Newell–Shaw–Simon, Samuel) and rigorously analyzed by Donald E. Knuth and Ronald W. Moore in their landmark 1975 paper *An Analysis of Alpha-Beta Pruning*, safely prunes subtrees that cannot influence the root value—reducing the search to $O(b^{d/2})$ leaves under optimal move ordering while guaranteeing exact equivalence with full minimax.

## Theorem Statement

Let `GameTree` be the inductive type of finite game trees with integer leaf payoffs (`leaf v`) and non-empty internal branching (`node first rest`).
- `minimaxEval isMax t` computes the exact alternating MAX/MIN value of `t`, with root value `minimax t := minimaxEval true t`.
- `minLeaf t` and `maxLeaf t` compute the minimum and maximum leaf payoffs in `t`.
- `alphaBetaEval isMax α β t` implements fail-soft Alpha-Beta pruning with window $(\alpha, \beta)$, cutting off remaining siblings at MAX nodes when $\beta \le v'$ (beta cutoff) and at MIN nodes when $v' \le \alpha$ (alpha cutoff), with root search `alphaBeta α β t := alphaBetaEval true α β t`.

Then:
1. **Knuth–Moore Alpha-Beta Specification (`knuth_moore_alpha_beta_spec`):** For every game tree $t$ and every window $\alpha < \beta$,
   - **Fail-low:** $\mathrm{minimax}(t) \le \alpha \implies \mathrm{alphaBeta}(\alpha, \beta, t) \le \alpha$,
   - **Exact:** $\alpha < \mathrm{minimax}(t) < \beta \implies \mathrm{alphaBeta}(\alpha, \beta, t) = \mathrm{minimax}(t)$,
   - **Fail-high:** $\beta \le \mathrm{minimax}(t) \implies \beta \le \mathrm{alphaBeta}(\alpha, \beta, t)$.
2. **Leaf Bounds (`minLeaf_le_minimaxEval`, `minimaxEval_le_maxLeaf`):** For every tree $t$ and player `isMax`,
   $$\mathrm{minLeaf}(t) \le \mathrm{minimaxEval}(\mathrm{isMax}, t) \le \mathrm{maxLeaf}(t).$$
3. **Full Root Equivalence (`alpha_beta_root_equivalence`):** Whenever the initial window strictly encloses all leaf payoffs ($\alpha < \mathrm{minLeaf}(t)$ and $\mathrm{maxLeaf}(t) < \beta$),
   $$\mathrm{alphaBeta}(\alpha, \beta, t) = \mathrm{minimax}(t).$$

## Proof Overview

- **Specification Relation (`ABSpec`):** We package the three Knuth–Moore clauses into `ABSpec α β m r` and prove it by mutual structural induction on `GameTree` and `List GameTree` simultaneously for `alphaBetaEval`, `alphaBetaMaxLoop`, and `alphaBetaMinLoop`.
- **Step Preservation (`abSpec_max_step`, `abSpec_min_step`):** At a MAX node with original window $(\alpha_0, \beta)$, current exact maximum $m_{\mathrm{acc}}$, and current estimate $v < \beta$ satisfying `ABSpec α₀ β m_acc v`, we evaluate the next child with tightened window $(\max(\alpha_0, v), \beta)$. Case analysis on $m_{\mathrm{acc}}$ and $m_x$ against $\alpha_0$ and $\beta$ shows that `ABSpec α₀ β (max m_acc mx) (max v vx)` is preserved.
- **Cutoff Soundness (`abSpec_max_cutoff`, `abSpec_min_cutoff`):** If a beta cutoff occurs ($\beta \le v'$), `ABSpec α₀ β m' v'` forces $\beta \le m'$. Since remaining MAX siblings can only increase the true maximum (`minimaxList_max_ge`), the final minimax value $m_{\mathrm{final}}$ satisfies $\beta \le m' \le m_{\mathrm{final}}$, so returning $v'$ immediately satisfies `ABSpec α₀ β m_final v'` without visiting the pruned subtrees. Dually for alpha cutoffs at MIN nodes.
- **Full Root Equivalence:** Combining `minLeaf t ≤ minimax t ≤ maxLeaf t` with $\alpha < \mathrm{minLeaf}(t)$ and $\mathrm{maxLeaf}(t) < \beta$ gives $\alpha < \mathrm{minimax}(t) < \beta$, so the exact clause of `knuth_moore_alpha_beta_spec` yields `alphaBeta α β t = minimax t`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.MinimaxAlphaBeta`) |
|---|---|
| Two-player zero-sum game tree | `GameTree` |
| Exact minimax evaluation & leaf bounds | `minimaxEval`, `minimax`, `minLeaf`, `maxLeaf` |
| Fail-soft Alpha-Beta pruning | `alphaBetaEval`, `alphaBetaMaxLoop`, `alphaBetaMinLoop`, `alphaBeta` |
| Knuth–Moore specification relation | `ABSpec` |
| Knuth–Moore specification theorem | `alphaBetaEval_spec`, `knuth_moore_alpha_beta_spec` |
| Leaf bounds & full root equivalence | `minLeaf_le_minimaxEval`, `minimaxEval_le_maxLeaf`, `alpha_beta_root_equivalence` |
