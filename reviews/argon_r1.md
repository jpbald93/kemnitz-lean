Here is the referee report, organized by the five requested categories.

### 1. Alignment of numbered statements with Lean signatures
No issues found. Every numbered statement in the paper matches its corresponding Lean signature in the statement sheet:
* **Theorem 1.1**: `int_kemnitz` proves the existence of a zero-sum subset of exact size `#t = n` for `#s ≥ 4n - 3` (even without `1 ≤ n`), while `kemnitz_sharp` and `kemnitzNumber_eq` (with `1 ≤ n`) establish that $4n - 3$ is the exact infimum and cannot be lowered.
* **Theorem 1.2**: The prose hypothesis $1 \le n \mid m$ (which in standard mathematical notation for positive integers implies $1 \le m$) matches the explicit Lean hypotheses `(hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m)` in `sConst_eq`, `etaConst_eq`, and `davConst_eq`, with `sConst` using `#t = m` and `etaConst` using `t.Nonempty ∧ #t ≤ m`.
* **Proposition 2.1, Corollaries 3.1–3.3, Lemma 3.4, and Theorem 3.5**: All hypotheses (`[Fact p.Prime]`, `3 ≤ p` throughout Section 3, the strict inequality `3 * (p - 1) < s.card` in `sgn_eq_zero`, and the subset size conditions) and conclusions match the signatures.

### 2. Numerical constants
No issues found. The line counts ($993 + 297 + 333 = 1\,623$), the 96 declarations, the build time ($57 + 13 + 20 = 90$ seconds, i.e., a minute and a half), the formulas for $s$, $\eta$, and $D$, and the brute-force test pairs in Section 5 are all internally consistent.

### 3. Proofs as prose
No issues found. The mathematical arguments in Sections 2–4—including the reduction modulo $p$ of $(p-1)^{|I|}$ in the Chevalley–Warning count, the dummy-point identity $S_c(X^+) = S_c(X) - S_{c-1}(X)$, the Lucas' theorem binomial coefficient reductions, the double counting in Lemma 3.4, the linear combination in Theorem 3.5, the multiplicative induction, and the rank-two bounds—are sound and accurately reflect the Lean proof steps described.

### 4. Prior-art section
No issues found. The comparison with PaperLib in the Abstract and Section 6 is transparent and accurate, the novelty claims are properly scoped to Kemnitz's conjecture, Reiher's theorem, and the general rank-two formulas for $s$ and $\eta$, and the list of searched repositories is appropriate.

### 5. Citations and bibliography

**Finding 1 — MAJOR**
* **Section**: Section 1.1 ( paragraphs 1, 3, and 4) and Section 7 (paragraph 1).
* **Quoted sentences**:
  * "Erdős, Ginzburg and Ziv [7] proved in 1961 that among any 2n − 1 integers there are n whose sum is divisible by n."
  * "In the language of zero-sum theory [8, 11], Theorem 1.1 says that the Erdős–Ginzburg–Ziv constant of ℤₙ ⊕ ℤₙ is s(ℤₙ ⊕ ℤₙ) = 4n − 3."
  * "**Theorem 1.2** (see [11, Theorem 5.8.3])."
  * "...is not the group-theoretic form a reader of [11] may expect."
* **Fix**: The citation numbers for [5], [6], [7], and [11] are scrambled in the text: [5] is Erdős–Ginzburg–Ziv (cited as [7]), [6] is the Gao–Geroldinger survey (uncited), [7] is the Geroldinger–Halter-Koch monograph containing Theorem 5.8.3 (cited as [11]), and [11] in the bibliography is actually Lean Pool. Replace `[7]` with `[5]` in the first sentence of Section 1.1, replace `[8, 11]` with `[6, 7]` in the third paragraph of Section 1.1, and replace `[11, Theorem 5.8.3]` and `[11]` in Theorem 1.2 and Section 7 with `[7, Theorem 5.8.3]` and `[7]`.

**Finding 2 — MINOR**
* **Section**: Section 6 (paragraph 3) and References ([2], [3], [4], [11], [19], [20]).
* **Quoted sentence**: "The searches, on 8 December 2026: Mathlib at the pin ... PaperLib at `e40841e` ... Lean Pool at `01db1d70` (Zakharov's asymptotic theorem s(F_p^d) = p·w(F_p^d) + o(p), no exact constant); the Isabelle Archive of Formal Proofs (993 entries: `Chevalley_Warning`, `Erdos_Ginzburg_Ziv` ...)."
* **Fix**: References [2], [3], [4], [11], [19], and [20] appear in the bibliography but are never cited by bracketed number in the text. Cite `[2]` alongside `[1]` in Section 1.1 (or remove it), and add the bracketed citations `[20]`, `[11]`, `[19]`, and `[3, 4]` at the corresponding mentions of PaperLib, Lean Pool, Zakharov's theorem, and the Isabelle AFP entries in Section 6.