# Theorem 53: Cooley–Tukey Fast Fourier Transform (FFT / NTT) — Butterfly Equivalence & Cyclic Convolution

## Historical Context

The **Fast Fourier Transform (FFT)** is widely regarded as one of the most important numerical algorithms of the twentieth century. Originally discovered in unpublished form by Carl Friedrich Gauss (1805) for asteroid orbit interpolation, it was independently rediscovered and popularized in modern algorithmic form by **James W. Cooley and John W. Tukey** (1965, *"An Algorithm for the Machine Calculation of Complex Fourier Series"*, *Mathematics of Computation* 19(90):297–301). Over finite modular rings $\mathbb{Z}/m\mathbb{Z}$ with a principal $2^k$-th root of unity, the exact integer analogue is the **Number Theoretic Transform (NTT)** (Pollard, 1971), which computes exact polynomial and integer convolutions in $O(n \log n)$ arithmetic operations without floating-point rounding error.

---

## Theorem Statement

Fix an integer modulus $m$ and define modular congruence `Cong m a b` as $m \mid (a - b)$ (proved equivalent to `a % m = b % m` whenever $m > 0$ in `cong_iff_emod`). Call $\omega \in \mathbb{Z}$ a **principal $2^k$-th root of unity** modulo $m$ (`IsPow2Root m k ω`) if $\omega \equiv 1 \pmod m$ for $k = 0$ and $\omega^{2^{k-1}} \equiv -1 \pmod m$ for $k \ge 1$.

Define:
- **Naive DFT / NTT:** $\mathrm{dft}_N(\omega, a)[j] = \sum_{i=0}^{N-1} a[i] \, \omega^{ij}$.
- **Radix-2 Cooley–Tukey FFT:** $\mathrm{fft}_0(\omega, a)[j] = a[0]$, and for $k + 1$ with $E = \mathrm{fft}_k(\omega^2, a_{\mathrm{even}})$, $O = \mathrm{fft}_k(\omega^2, a_{\mathrm{odd}})$, and $h = 2^k$:
  $$\mathrm{fft}_{k+1}(\omega, a)[j] = \begin{cases} E[j] + \omega^j O[j], & j < h, \\ E[j - h] - \omega^{j - h} O[j - h], & j \ge h. \end{cases}$$
- **Cyclic Convolution:** $(a * b)[r] = \sum_{i=0}^{N-1} a[i] \, b[(r + N - i) \bmod N]$.

1. **Cooley–Tukey Butterfly Equivalence (`fft_equiv_dft`, `fft_emod_eq_dft_emod`):** For every $k \in \mathbb{N}$, every principal $2^k$-th root of unity $\omega$ modulo $m$, every vector $a$, and every frequency $j < 2^k$,
   $$\mathrm{fft}_k(\omega, a)[j] \equiv \mathrm{dft}_{2^k}(\omega, a)[j] \pmod m.$$
2. **Cyclic Convolution Theorem (`dft_cyclicConv`, `fft_cyclicConv`):** If $\omega^N \equiv 1 \pmod m$, then for every frequency $j$,
   $$\mathrm{dft}_N(\omega, a * b)[j] \equiv \mathrm{dft}_N(\omega, a)[j] \cdot \mathrm{dft}_N(\omega, b)[j] \pmod m.$$
   In particular, for any principal $2^k$-th root of unity $\omega$ and $j < 2^k$,
   $$\mathrm{fft}_k(\omega, a * b)[j] \equiv \mathrm{fft}_k(\omega, a)[j] \cdot \mathrm{fft}_k(\omega, b)[j] \pmod m.$$

---

## Proof Overview

- **Root-of-Unity Reduction:** Squaring a principal $2^{k+1}$-th root of unity yields a principal $2^k$-th root (`isPow2Root_sq`), and every principal $2^k$-th root satisfies $\omega^{2^k} \equiv 1 \pmod m$ (`isPow2Root_pow_eq_one`).
- **Butterfly Induction:** Splitting `sumN (2 * 2^k)` into even and odd indices (`sumN_even_odd`) factors out $\omega^j$ from the odd sum. For $j < 2^k$, the induction hypothesis applies directly. For $2^k \le j < 2^{k+1}$, writing $j = j' + 2^k$ uses $(\omega^2)^{i \cdot 2^k} \equiv 1$ and $\omega^{j' + 2^k} \equiv -\omega^{j'}$ to match the butterfly subtraction.
- **Cyclic Reindexing:** Expanding `dft N ω (cyclicConv N a b) j`, exchanging summation order (`sumN_swap`), splitting the inner sum at $i$, and reindexing via `sumN_cyclic_shift` factors the double sum into `dft N ω a j * dft N ω b j` using $\omega^N \equiv 1 \pmod m$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Congruence vs. Remainder Equivalence | `Algorithms.DiscreteFourierTransformFFT.cong_iff_emod` |
| Squaring a Principal $2^{k+1}$-th Root | `Algorithms.DiscreteFourierTransformFFT.isPow2Root_sq` |
| $\omega^{2^k} \equiv 1 \pmod m$ | `Algorithms.DiscreteFourierTransformFFT.isPow2Root_pow_eq_one` |
| Cooley–Tukey FFT Butterfly Equivalence | `Algorithms.DiscreteFourierTransformFFT.fft_equiv_dft` |
| Butterfly Equivalence (Remainder Form) | `Algorithms.DiscreteFourierTransformFFT.fft_emod_eq_dft_emod` |
| Cyclic Convolution Theorem (DFT) | `Algorithms.DiscreteFourierTransformFFT.dft_cyclicConv` |
| Cyclic Convolution Theorem (FFT) | `Algorithms.DiscreteFourierTransformFFT.fft_cyclicConv` |
