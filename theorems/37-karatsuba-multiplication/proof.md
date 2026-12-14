# Karatsuba Fast Multiplication: Algebraic Correctness & $O(n^{\log_2 3})$ Bound

## Historical Context

For millennia, integer multiplication was universally believed to require $\Omega(n^2)$ single-digit operations—a conjecture Andrey Kolmogorov explicitly posed in a 1960 seminar at Moscow State University. Within a week, his 23-year-old student Anatoly Karatsuba refuted the conjecture by discovering a divide-and-conquer algorithm that multiplies two $n$-digit numbers in $O(n^{\log_2 3}) \approx O(n^{1.585})$ time (published with Yuri Ofman in 1962). Karatsuba's algorithm launched the field of fast algebraic algorithms, directly inspiring Toom–Cook multiplication, Schönhage–Strassen FFT multiplication, and Strassen's sub-cubic matrix multiplication.

## Theorem Statement

Let $B \in \mathbb{N}$ be a radix and write $x = x_1 B + x_0$, $y = y_1 B + y_0$ with $x_1 = \lfloor x / B \rfloor$, $x_0 = x \bmod B$, and similarly for $y$. Let `karatsuba k x y` denote recursive Karatsuba multiplication at depth $k$ (splitting at radix $B = 2^{2^k}$ on step $k+1$), and let `karatsubaMults k` and `schoolbookMults k` count base-case multiplications. Then:

1. **Karatsuba's 3-Multiplication Identity (`karatsuba_identity_int`, `karatsuba_identity`):**
   Setting $z_2 = x_1 y_1$, $z_0 = x_0 y_0$, and $z_1 = (x_1 + x_0)(y_1 + y_0) - z_2 - z_0$, we have $z_2 + z_0 \le (x_1 + x_0)(y_1 + y_0)$ (no natural-number underflow) and
   $$z_2 B^2 + z_1 B + z_0 = (x_1 B + x_0)(y_1 B + y_0)$$
   over both $\mathbb{Z}$ and $\mathbb{N}$.
2. **Exactness of Recursive Karatsuba (`karatsuba_correct`):** For all $k, x, y \in \mathbb{N}$,
   $$\mathrm{karatsuba}(k, x, y) = x \cdot y.$$
3. **Sub-Quadratic Multiplication Complexity (`karatsubaMults_eq`, `three_pow_lt_four_pow`, `karatsuba_strictly_subquadratic`):**
   $$\mathrm{karatsubaMults}(k) = 3^k = n^{\log_2 3} \quad (n = 2^k),$$
   and for every $k \ge 1$ ($n \ge 2$),
   $$\mathrm{karatsubaMults}(k) = 3^k < 4^k = (2^k)^2 = \mathrm{schoolbookMults}(k).$$

## Proof Overview

- **Algebraic Identity & No Underflow:** Expanding $(x_1 + x_0)(y_1 + y_0) = x_1 y_1 + x_1 y_0 + x_0 y_1 + x_0 y_0$ immediately shows $x_1 y_1 + x_0 y_0 \le (x_1 + x_0)(y_1 + y_0)$ in $\mathbb{N}$, so the middle term $z_1 = (x_1 + x_0)(y_1 + y_0) - z_2 - z_0$ equals $x_1 y_0 + x_0 y_1$ without underflow. Substituting $z_2, z_1, z_0$ into $z_2 B^2 + z_1 B + z_0$ recovers $(x_1 B + x_0)(y_1 B + y_0)$.
- **Recursive Correctness:** By induction on recursion depth $k$ (generalizing $x, y$), the base case $k = 0$ is definitional, and the inductive step replaces the three recursive calls `karatsuba k` by products via the inductive hypothesis, applies `karatsuba_identity`, and reassembles $x$ and $y$ via `base_split` ($(x / B) \cdot B + (x \bmod B) = x$).
- **Complexity Bound:** Simple inductions establish `karatsubaMults k = 3 ^ k`, `schoolbookMults k = 4 ^ k = (2 ^ k) ^ 2`, and `3 ^ k < 4 ^ k` for all $k \ge 1$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.KaratsubaMultiplication`) |
|---|---|
| Base-$B$ splitting $x = \lfloor x/B \rfloor B + (x \bmod B)$ | `base_split` |
| 3-multiplication identity over $\mathbb{Z}$ and $\mathbb{N}$ | `karatsuba_identity_int`, `karatsuba_middle_ge`, `karatsuba_middle_eq`, `karatsuba_identity` |
| Recursive Karatsuba algorithm & correctness | `karatsuba`, `karatsuba_correct` |
| Multiplication counters & closed forms | `karatsubaMults`, `schoolbookMults`, `karatsubaMults_eq`, `schoolbookMults_eq` |
| Strict sub-quadraticity $3^k < 4^k = (2^k)^2$ | `four_pow_eq_two_pow_sq`, `three_pow_lt_four_pow`, `karatsuba_strictly_subquadratic` |
