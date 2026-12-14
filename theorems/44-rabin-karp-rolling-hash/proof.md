# Rabin–Karp String Matching & Polynomial Rolling Hash Invariant

## Historical Context

The Rabin–Karp string matching algorithm was introduced by Richard M. Karp and Michael O. Rabin in 1987 (*Efficient Randomized Pattern-Matching Algorithms*, IBM Journal of Research and Development). By fingerprinting substrings via modular polynomial evaluation and updating the hash of a sliding window in $O(1)$ arithmetic operations (a *rolling hash*), the algorithm achieves $O(n + m)$ expected running time while preserving exactness through character-by-character verification upon hash collisions.

## Theorem Statement

Let strings be represented as lists of natural-number codepoints $s \in \mathbb{N}^*$. Fix a base $B \in \mathbb{N}$ and a modulus $M > 0$. Define the unreduced polynomial value $\mathrm{polyVal}(B, s)$ via Horner's rule:
$$\mathrm{polyVal}(B, [c_0, \dots, c_{k-1}]) = \sum_{j=0}^{k-1} c_j B^{k-1-j},$$
and let $\mathrm{polyHash}(B, M, s)$ compute the same Horner recurrence modulo $M$ at every step.

Define the $O(1)$ underflow-free rolling hash transition for a window of length $k + 1$ with precomputed $\mathrm{pow} = B^k \bmod M$:
$$\mathrm{rollHash}(B, M, \mathrm{pow}, h, c_{\mathrm{out}}, c_{\mathrm{in}}) = \Bigl(\bigl((h + M - (c_{\mathrm{out}} \cdot \mathrm{pow}) \bmod M) \bmod M\bigr) \cdot B + c_{\mathrm{in}}\Bigr) \bmod M.$$

For a pattern `pat` and text `txt`, let $\mathrm{window}(\mathrm{txt}, i, m) = (\mathrm{txt}.\mathrm{drop}\ i).\mathrm{take}\ m$, and define $\mathrm{MatchesAt}(\mathrm{pat}, \mathrm{txt}, i) \iff i + |\mathrm{pat}| \le |\mathrm{txt}| \land \mathrm{window}(\mathrm{txt}, i, |\mathrm{pat}|) = \mathrm{pat}$.

**Theorem (Rabin–Karp Correctness & Rolling Hash Invariant).** For any base $B \in \mathbb{N}$ and modulus $M > 0$:
1. **Horner Modular Equivalence:** $\mathrm{polyHash}(B, M, s) = \mathrm{polyVal}(B, s) \bmod M$.
2. **Zero False Negatives:** $s_1 = s_2 \implies \mathrm{polyHash}(B, M, s_1) = \mathrm{polyHash}(B, M, s_2)$.
3. **Rolling Hash Algebraic Invariant:** For all $c, d \in \mathbb{N}$ and $w \in \mathbb{N}^*$,
   $$\mathrm{rollHash}\bigl(B, M, B^{|w|} \bmod M, \mathrm{polyHash}(B, M, c :: w), c, d\bigr) = \mathrm{polyHash}(B, M, w \mathbin{+\!+} [d]).$$
4. **Exact Match Soundness and Completeness:** For every pattern `pat`, text `txt`, and index $i \in \mathbb{N}$,
   $$i \in \mathrm{rabinKarp}(B, M, \mathrm{pat}, \mathrm{txt}) \iff \mathrm{MatchesAt}(\mathrm{pat}, \mathrm{txt}, i).$$

## Proof Overview

- **Polynomial Decomposition (`polyVal_cons`, `polyVal_snoc`, `polyHash_eq_polyVal_mod`):** By induction on the string, $\mathrm{polyVal}(B, c :: w) = \mathrm{polyVal}(B, w) + c \cdot B^{|w|}$ and $\mathrm{polyVal}(B, w \mathbin{+\!+} [d]) = \mathrm{polyVal}(B, w) \cdot B + d$, and step-by-step modular reduction in `polyHashAux` agrees with `polyVal % mod`.
- **Rolling Hash Invariant (`rollHash_invariant`):** Writing $r = \mathrm{polyVal}(B, w) \bmod M < M$ and $t = (c \cdot B^{|w|}) \bmod M < M$, case analysis on $r + t < M$ versus $r + t \ge M$ shows that adding $M$ before subtracting $t$ completely avoids natural-number underflow and recovers $r$ modulo $M$. Multiplying by $B$ and adding $d$ modulo $M$ then equals $\mathrm{polyHash}(B, M, w \mathbin{+\!+} [d])$.
- **Window Shift Identities (`window_cons_split`, `window_snoc_split`):** For $m > 0$ and $i + m < |\mathrm{txt}|$, the window at $i$ decomposes as $\mathrm{txt}[i] :: w$ and the window at $i + 1$ as $w \mathbin{+\!+} [\mathrm{txt}[i + m]]$, where $w = \mathrm{window}(\mathrm{txt}, i + 1, m - 1)$ has length $m - 1$.
- **Scan-and-Verify Correctness (`rabinKarpLoop_mem`, `rabinKarp_mem_iff`):** By induction on the remaining window count, `rabinKarpLoop` maintains the loop invariant $h = \mathrm{polyHash}(B, M, \mathrm{window}(\mathrm{txt}, i, m))$. Checking the hash filter followed by exact window equality yields zero false positives (by exact verification) and zero false negatives (since equal windows necessarily have equal hashes).

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Unreduced polynomial value | `Algorithms.RabinKarpRollingHash.polyVal` |
| Modular polynomial hash | `Algorithms.RabinKarpRollingHash.polyHash` |
| Horner modular equivalence | `Algorithms.RabinKarpRollingHash.polyHash_eq_polyVal_mod` |
| Zero false negatives | `Algorithms.RabinKarpRollingHash.polyHash_eq_of_eq` |
| $O(1)$ rolling hash update | `Algorithms.RabinKarpRollingHash.rollHash` |
| Rolling hash algebraic invariant | `Algorithms.RabinKarpRollingHash.rollHash_invariant` |
| Window extraction & match predicate | `window`, `MatchesAt` |
| Rabin–Karp scan-and-verify algorithm | `rabinKarpLoop`, `rabinKarp` |
| Exact match soundness & completeness | `Algorithms.RabinKarpRollingHash.rabinKarp_mem_iff` |
