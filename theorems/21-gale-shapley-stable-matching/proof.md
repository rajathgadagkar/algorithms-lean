# Gale–Shapley Stable Matching: Termination, Perfection, Stability & Proposer-Optimality

## Historical Context

In 1962, David Gale and Lloyd Shapley published *"College Admissions and the Stability of Marriage"* in the *American Mathematical Monthly*, introducing the **Stable Marriage Problem** and the **Deferred-Acceptance Algorithm**. They proved that every instance with equal numbers of proposers and receivers admits a stable matching—one with no *blocking pair* who would both prefer to leave their assigned partners for each other—and that their algorithm always finds the unique matching that is simultaneously optimal for every proposer.

This result became the cornerstone of market design and matching theory, underlying the National Resident Matching Program (NRMP) for medical residencies, public school choice systems in New York and Boston, and kidney exchange clearinghouses. In 2012, Lloyd Shapley and Alvin Roth were awarded the Nobel Memorial Prize in Economic Sciences for their work on stable allocations and market design.

## Theorem Statement

Let $n \in \mathbb{N}$ and let $\mathcal{I}$ be a stable matching instance with $n$ proposers and $n$ receivers indexed by $\mathrm{Fin}\,n$, where:
- Each proposer $p$ has a strict total preference ranking $\mathrm{propRank}(p, \cdot) : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ (with inverse preference list $\mathrm{propPref}(p, \cdot)$, rank $0$ most preferred);
- Each receiver $w$ has a strict total preference ranking $\mathrm{recvRank}(w, \cdot) : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ (injective, smaller rank more preferred).

A matching $M : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is **perfect** if it is a bijection. A pair $(p, w)$ **blocks** $M$ if $p$ strictly prefers $w$ to $M(p)$ and $w$ strictly prefers $p$ to $M^{-1}(w)$. A matching is **stable** if it is perfect and has no blocking pairs.

Then the Gale–Shapley deferred-acceptance algorithm (`galeShapley`) satisfies:
1. **Termination (`gs_terminates`):** The algorithm terminates after at most $n^2$ proposals with no remaining free proposer who has unproposed receivers.
2. **Perfection (`gs_perfect`):** The resulting matching $M = \mathrm{galeShapley}(\mathcal{I})$ is a bijection $\mathrm{Fin}\,n \to \mathrm{Fin}\,n$.
3. **Stability (`gs_stable`):** $M$ is a stable matching (no blocking pair exists).
4. **Proposer-Optimality (`gs_proposer_optimal`):** For *every* stable matching $M'$ and *every* proposer $p$,
   $$\mathrm{propRank}(p, M(p)) \le \mathrm{propRank}(p, M'(p)),$$
   i.e., every proposer receives their best valid partner across all stable matchings.

## Proof Overview

The proof maintains a five-part loop invariant `Inv` across every proposal step (`proposeStep`):
1. **Bound:** Every proposer has made at most $n$ proposals (`nextIdx p ≤ n`).
2. **Consistency:** `propMatch p = some w ↔ engaged w = some p`.
3. **Proposed:** Every currently matched proposer has already proposed to their current partner.
4. **Rejection Monotonicity:** Whenever proposer $p$ has proposed to receiver $w$ and is not currently matched with $w$, receiver $w$ is currently engaged to some proposer $p'$ whom $w$ strictly prefers over $p$.
5. **No Valid Partner Rejected:** Whenever proposer $p$ has been rejected by receiver $w$, no stable matching $M'$ can pair $p$ with $w$.

From this invariant:
- **Termination:** Each step increases the potential $\sum_p \mathrm{nextIdx}(p)$ by $1$, and this sum is bounded above by $n^2$. Thus at most $n^2$ proposals occur before `findFree` returns `none`.
- **Perfection:** If any proposer $p_0$ remained unmatched at termination, then $\mathrm{nextIdx}(p_0) = n$, so $p_0$ proposed to all $n$ receivers. By Rejection Monotonicity, every receiver is engaged to some proposer. Consistency gives an injection from all $n$ receivers into the matched proposers; by the finite pigeonhole principle (`fin_surj_of_inj`), this map is surjective, so $p_0$ must be matched—contradiction.
- **Stability:** If $p$ strictly prefers $w$ to $M(p)$, then $p$ proposed to $w$ before $M(p)$ and was rejected. By Rejection Monotonicity, $w$'s final partner $p'$ is strictly preferred by $w$ over $p$, so $(p, w)$ cannot block $M$.
- **Proposer-Optimality:** The key lemma `no_stable_match_when_rejected` shows that whenever $w$ rejects $p_{\mathrm{lose}}$ in favor of $p_{\mathrm{win}}$ (and $p_{\mathrm{win}}$ has never been rejected by any valid partner preferred to $w$), no stable matching $M'$ can pair $p_{\mathrm{lose}}$ with $w$—otherwise $(p_{\mathrm{win}}, w)$ would block $M'$. At termination, if any stable matching $M'$ gave $p$ a strictly better partner $M'(p)$ than $M(p)$, then $p$ would have been rejected by $M'(p)$, contradicting the fifth invariant.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.GaleShapley`) |
|---|---|
| Stable matching instance | `Instance` |
| Strict proposer/receiver preferences | `pPrefers`, `rPrefers` |
| Perfect matching, blocking pair, stability | `IsPerfectMatching`, `Blocks`, `IsStable` |
| Finite pigeonhole on `Fin n` | `fin_surj_of_inj` |
| Algorithm state & proposal step | `State`, `initState`, `findFree`, `proposeStep`, `runGS`, `galeShapley` |
| Five-part loop invariant | `Inv`, `inv_init`, `inv_proposeStep` |
| Termination in $\le n^2$ proposals | `gs_terminates` |
| Perfection (bijection) | `gs_all_proposers_matched`, `gs_perfect` |
| Stability | `gs_stable` |
| Proposer-Optimality | `no_stable_match_when_rejected`, `gs_proposer_optimal` |
