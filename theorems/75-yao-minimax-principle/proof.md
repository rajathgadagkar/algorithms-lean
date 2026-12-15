# Yao's Minimax Principle & Zero-Sum Matrix Game Weak Duality

## Historical Context

In 1928, John von Neumann established the Minimax Theorem for finite two-player zero-sum games. In 1977, Andrew Chi-Chih Yao applied this game-theoretic framework to computational complexity, formulating **Yao's Minimax Principle**: to prove a lower bound on the worst-case expected running time (or cost) of *any* randomized algorithm on a finite set of inputs, it suffices to exhibit a single probability distribution $p$ over inputs and lower-bound the expected cost of the *best deterministic* algorithm against $p$. The lower-bound direction relies solely on **weak duality** of zero-sum games and finite linearity of expectation, making it one of the most versatile tools in randomized algorithms and complexity theory.

## Theorem Statement

Let $M : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \mathbb{N}$ (`CostMatrix m n`) be a finite cost matrix ($m, n > 0$), where rows $i \in \mathrm{Fin}\,m$ index inputs and columns $j \in \mathrm{Fin}\,n$ index deterministic algorithms. A finite discrete probability distribution (`Dist k`) is represented in exact non-negative integer arithmetic as a weight vector `weight : Fin k → Nat` with strictly positive total weight `total := sumFin weight > 0` (avoiding floating-point rounding). Define the scaled expectations:
- `detCost M p j` $= \sum_i p_i M(i, j)$ (expected cost of deterministic algorithm $j$ against $p$, scaled by $W_p$);
- `randCost M q i` $= \sum_j q_j M(i, j)$ (expected cost of randomized algorithm $q$ on input $i$, scaled by $W_q$);
- `expCost M p q` $= \sum_i p_i \left(\sum_j q_j M(i, j)\right)$ (bilinear expectation, scaled by $W_p W_q$);
- `minDetCost M hn p` $= \min_{j} \mathrm{detCost}(M, p, j)$;
- `maxRandCost M hm q` $= \max_{i} \mathrm{randCost}(M, q, i)$.

**Theorem (Yao's Minimax Principle & Weak Duality).** For any cost matrix $M$ ($m, n > 0$), any input distribution $p : \mathrm{Dist}\,m$ with total weight $W_p > 0$, and any randomized algorithm $q : \mathrm{Dist}\,n$ with total weight $W_q > 0$:
1. *(Bilinear Expectation Identity)*
   $$\sum_{i} p_i \left(\sum_{j} q_j M(i, j)\right) = \sum_{j} q_j \left(\sum_{i} p_i M(i, j)\right).$$
2. *(Weak Duality)*
   $$W_q \cdot \mathrm{minDetCost}(M, p) \le \mathrm{expCost}(M, p, q) \le W_p \cdot \mathrm{maxRandCost}(M, q).$$
3. *(Yao's Minimax Lower-Bound Principle)*
   $$W_q \cdot \mathrm{minDetCost}(M, p) \le W_p \cdot \mathrm{maxRandCost}(M, q),$$
   i.e., $\frac{\mathrm{minDetCost}(M, p)}{W_p} \le \frac{\mathrm{maxRandCost}(M, q)}{W_q}$.

## Proof Overview

1. **Bilinear Expectation Identity (`expCost_comm`):** Using distributivity of multiplication over finite sums (`sumFin_mul_left`), finite double-sum commutation (`sumFin_comm`), and commutativity of `Nat` multiplication (`Nat.mul_left_comm`), we exchange the order of summation to obtain $\mathrm{expCost}(M, p, q) = \sum_j q_j \cdot \mathrm{detCost}(M, p, j)$.
2. **Weak Duality Bounds (`weak_duality_lower`, `weak_duality_upper`, `weak_duality_bounds`):**
   - For every deterministic algorithm $j$, $\mathrm{minDetCost}(M, p) \le \mathrm{detCost}(M, p, j)$ (`minFin_le`). Multiplying by $q_j$ and summing over $j$ gives $W_q \cdot \mathrm{minDetCost}(M, p) \le \sum_j q_j \cdot \mathrm{detCost}(M, p, j) = \mathrm{expCost}(M, p, q)$.
   - For every input $i$, $\mathrm{randCost}(M, q, i) \le \mathrm{maxRandCost}(M, q)$ (`maxFin_ge`). Multiplying by $p_i$ and summing over $i$ gives $\mathrm{expCost}(M, p, q) \le W_p \cdot \mathrm{maxRandCost}(M, q)$.
3. **Yao's Principle & Attainability (`yao_minimax_principle`, `yao_minimax_attained`, `pure_maxmin_le_minmax`):** Chaining the two weak duality inequalities proves Yao's principle immediately. Witnessing the minimum and maximum over `Fin` (`minFin_exists`, `maxFin_exists`) yields attaining strategies $(j^*, i^*)$ and pure-strategy weak duality $\max_i \min_j M(i, j) \le \min_j \max_i M(i, j)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.YaoMinimax`) |
|---|---|
| Finite discrete distribution (exact integer weights) | `Dist`, `Dist.total` |
| Finite zero-sum cost matrix | `CostMatrix` |
| Finite sums, minima, and maxima over `Fin` | `sumFin`, `minFin`, `maxFin`, `minFin_exists`, `maxFin_exists` |
| Deterministic, randomized, and bilinear costs | `detCost`, `randCost`, `expCost` |
| Best deterministic response & worst-case randomized cost | `minDetCost`, `maxRandCost` |
| (1) Bilinear expectation identity | `expCost_comm` |
| (2) Weak duality inequalities | `weak_duality_lower`, `weak_duality_upper`, `weak_duality_bounds` |
| (3) Yao's minimax lower-bound principle | `yao_minimax_principle`, `yao_minimax_attained` |
| Pure-strategy weak duality | `pure_maxmin_le_minmax` |
