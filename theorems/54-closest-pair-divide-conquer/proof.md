# Theorem 54: Closest Pair of Points — Divide-and-Conquer & Strip Packing Bound

## Historical Context

Finding the **closest pair** among $n$ points in the Euclidean plane is a cornerstone problem of computational geometry. Naive pairwise comparison takes $\Theta(n^2)$ time. **Michael Ian Shamos and Dan Hoey** (1975, *"Closest-Point Problems"*, *FOCS 1975*, pp. 151–162) gave the first $O(n \log n)$ divide-and-conquer algorithm (later simplified by Bentley and Shamos, 1976). The key geometric insight is that once the plane is split by a vertical line $x = x_m$ into left and right halves with minimum squared distances $d_L$ and $d_R$ (and $d = \min(d_L, d_R)$), any closer pair must lie inside a vertical strip of half-width $\sqrt{d}$ around $x_m$, and within any $2\delta \times \delta$ rectangle in the strip, a packing argument bounds the number of mutually $\delta$-separated points by a small constant ($8$), ensuring linear-time strip merging and an $O(n \log n)$ recurrence.

---

## Theorem Statement

Let `Pt := Int × Int` with exact squared Euclidean distance `dist2 p q = (p.1 - q.1)^2 + (p.2 - q.2)^2`, and write `PairwiseDistGe pts d` for $\forall p, q \in \mathrm{pts},\, p \ne q \implies d \le \mathrm{dist2}(p, q)$.

1. **Divide-and-Conquer Strip Soundness (`divide_conquer_strip_soundness`, `divide_conquer_merge_correct`):**
   Suppose `L` and `R` are separated by $x = x_m$ ($\forall p \in L,\, p_x \le x_m$ and $\forall q \in R,\, x_m \le q_x$) with `PairwiseDistGe L dL` and `PairwiseDistGe R dR`, and let $d = \min(d_L, d_R)$. Then for every distinct pair $(p, q)$ in `L ++ R` with $\mathrm{dist2}(p, q) < d$:
   - $(p, q)$ straddles the dividing line: $(p \in L \land q \in R) \lor (p \in R \land q \in L)$;
   - both endpoints lie strictly inside the vertical strip: $(p_x - x_m)^2 < d$ and $(q_x - x_m)^2 < d$;
   - their vertical gap satisfies $(p_y - q_y)^2 < d$.
   Consequently, if $d_{\mathrm{strip}}$ lower-bounds $\mathrm{dist2}(p, q)$ over all distinct strip pairs with vertical gap $< d$, then $\min(d, d_{\mathrm{strip}})$ lower-bounds all distinct pairs in `L ++ R`.

2. **Constant-Size Strip Packing Theorem (`same_subBox_dist2_lt`, `strip_packing_bound`):**
   For any $\delta > 0$, partition the $2\delta \times \delta$ strip rectangle `InStripBox xm y0 δ` ($[x_m - \delta, x_m + \delta) \times [y_0, y_0 + \delta)$) into $4 \times 2 = 8$ sub-boxes of side $\delta / 2$ via `stripSubBox xm y0 δ : Pt → Fin 8` (implemented with exact doubled integer coordinates $2 p_x, 2 p_y$ so no parity or rounding assumption on $\delta$ is needed).
   - Any two points in the rectangle landing in the same sub-box satisfy $\mathrm{dist2}(p, q) < \delta^2$.
   - Therefore, any `Nodup` list $S$ of points in `[xm - δ, xm + δ) × [y0, y0 + δ)` with `PairwiseDistGe S (δ * δ)` satisfies
     $$|S| \le 8.$$

---

## Proof Overview

- **Strip Soundness:** If both $p, q$ belonged to $L$ (or both to $R$), `PairwiseDistGe` would give $\mathrm{dist2}(p, q) \ge d$, contradicting $\mathrm{dist2}(p, q) < d$. Thus $p, q$ straddle $x = x_m$, so $|p_x - x_m| \le |p_x - q_x|$ and $|q_x - x_m| \le |p_x - q_x|$, yielding $(p_x - x_m)^2, (q_x - x_m)^2 \le (p_x - q_x)^2 \le \mathrm{dist2}(p, q) < d$ and $(p_y - q_y)^2 \le \mathrm{dist2}(p, q) < d$.
- **Exact Doubled-Coordinate 8-Box Pigeonhole:** Scaling coordinates by $2$ partitions $[2x_m - 2\delta, 2x_m + 2\delta) \times [2y_0, 2y_0 + 2\delta)$ into $4 \times 2 = 8$ exact integer boxes of width $\delta$ and height $\delta$. Any two points $p, q$ in the same box satisfy $|2(p_x - q_x)| < \delta$ and $|2(p_y - q_y)| < \delta$, hence $4\,\mathrm{dist2}(p, q) < 2\delta^2 < 4\delta^2$, i.e., $\mathrm{dist2}(p, q) < \delta^2$. Thus `stripSubBox` is injective on any $\delta$-separated `Nodup` list $S$, and finite pigeonhole into `List.finRange 8` proves `S.length ≤ 8`.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Squared Distance Symmetry | `Algorithms.ClosestPairDivideConquer.dist2_symm` |
| Squared Distance Non-Negativity | `Algorithms.ClosestPairDivideConquer.dist2_nonneg` |
| Divide-and-Conquer Strip Soundness | `Algorithms.ClosestPairDivideConquer.divide_conquer_strip_soundness` |
| Divide-and-Conquer Global Merge Correctness | `Algorithms.ClosestPairDivideConquer.divide_conquer_merge_correct` |
| Sub-Box Diameter Bound ($\mathrm{dist2} < \delta^2$) | `Algorithms.ClosestPairDivideConquer.same_subBox_dist2_lt` |
| Constant-Size Strip Packing Bound ($\|S\| \le 8$) | `Algorithms.ClosestPairDivideConquer.strip_packing_bound` |
