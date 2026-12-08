Here is the second-round referee report on the revised manuscript, following the requested order of categories.

### 1. Numbered statements vs. Lean signatures
**Status:** One minor finding; all mathematical hypotheses, inequality directions, and conclusions match the statement sheet.

*In particular:*
* **Theorem 1.1:** Matches `int_kemnitz` (where $1 \le n$ is not even needed by the Lean statement because $n=0$ is trivial, and $1 \le n$ is present in `kemnitz_sharp` and `kemnitzNumber_eq`). The claim "the number $4n-3$ cannot be lowered: for every shorter length there are families with no such $n$" is accurately justified by `kemnitz_sharp` combined with the embedding argument into `Fin L` used to prove `kemnitzNumber_eq`.
* **Theorem 1.2:** Stated for $n \ge 1, m \ge 1$ with $n \mid m$, which matches the exact hypotheses `(hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m)` of `sConst_eq`, `etaConst_eq`, and `davConst_eq`.
* **Proposition 2.1, Corollaries 3.1–3.3, Lemma 3.4, Theorem 3.5:** All hypotheses ($p \ge 3$ prime, $|X| > 3(p-1)$, $|X| = 4p-3$, $|J| = 3p$, etc.) and conclusions ($#t = n$ vs. $#t \le m$, $0 < \rho_p(X)$, etc.) match the Lean signatures verbatim.

**Finding 1 (MINOR — §1.2, p. 3)**
* **Quoted sentence:** `"We also give the forms with values in (ℤ/n)² and in ℤₙ ⊕ ℤₘ (zmod_kemnitz, zmod_rank_two), Reiher's formulation with a set of lattice points and an integral centroid (lattice)..."`
* **Issue:** In `lattice` (`∀ (S : Finset (ℤ × ℤ)), 4 * n - 3 ≤ S.card → ...`), `S` is a `Finset (ℤ × ℤ)` of distinct points rather than an indexed family allowing repetitions, which slightly differs from the "repetitions allowed" formulation of Theorem 1.1 (though the distinct-point version follows immediately from the family version).
* **Fix:** Clarify that `lattice` is stated for a finite set `S : Finset (ℤ × ℤ)` of distinct lattice points (which is in fact Reiher's original phrasing).

---

### 2. Numerical constants and internal consistency
**Status:** Clean.
* The line counts $993 + 297 + 333 = 1\,623$ and the declaration count (96) are consistent across the Abstract, §1.2, and §5.
* The build times $57\text{ s} + 13\text{ s} + 20\text{ s} = 90\text{ s}$ match "about a minute and a half".
* All formulas ($s = 2n+2m-3$, $\eta = 2n+m-2$, $D = n+m-1$, $s(\mathbb{Z}_n^2) = 4n-3$, $\eta(\mathbb{Z}_n^2) = 3n-2$) and the counterexample values in §5 (`sConst 2 3 = 0 ≠ 7`, `sConst 2 0 = 0 ≠ 1`) are arithmetically right.
* Every pair $(n,m)$ listed in the brute-force check of §5 satisfies $1 \le n \mid m$.

---

### 3. Proofs as prose
**Status:** Clean.
* **Signed Chevalley–Warning & dummy point (§2):** The degree sum is $(p-1) + (p-1) + (p-1) = 3(p-1) < |X|$. Each support $I$ contributes $(p-1)^{|I|} \equiv (-1)^{|I|} \pmod p$ non-zero solutions. Adjoining $0 \in \mathbb{F}_p^2$ splits subsets of $X^+$ into those without the new index (contributing $S_c(X)$) and those with it (size $|I|+1 \equiv c \iff |I| \equiv c-1$, sign $(-1)^{|I|+1} = -(-1)^{|I|}$, contributing $-S_{c-1}(X)$), giving $S_c(X^+) = S_c(X) - S_{c-1}(X)$.
* **Lucas' theorem step (§3, Cor. 3.3(b)):** For $p \ge 3$:
  $$\binom{4p-3}{3p-3} = \binom{3p+(p-3)}{2p+(p-3)} \equiv \binom{3}{2}\binom{p-3}{p-3} = 3, \quad \binom{3p-2}{2p-2} \equiv \binom{2}{1}\binom{p-2}{p-2} = 2,$$
  $$\binom{3p-3}{2p-3} \equiv \binom{2}{1}\binom{p-3}{p-3} = 2, \quad \binom{2p-2}{p-2} \equiv \binom{1}{0}\binom{p-2}{p-2} = 1, \quad \binom{2p-3}{p-3} \equiv \binom{1}{0}\binom{p-3}{p-3} = 1.$$
  All five coefficients $3, -2, -2, 1, 1$ are exact.
* **Double counting (§3, Lemma 3.4):** Since $|X| = 4p-3$, for $|A| = p-1$ we have $|X \setminus A| = 3p-2$, and $(X \setminus A) \setminus B$ has size $(3p-2) - (p-2) = 2p$ and sum $\sum_X a_i - 0 - \sum_X a_i = 0$. Similarly, for $|B| = p-2$, $|X \setminus B| = 3p-1$, and $(X \setminus B) \setminus A$ has size $2p$ and sum $0$; and $X \setminus B$ has size $3p-1$ and sum $0$, so the number of such $B$ is $\rho_{3p-1}(X) = s$. Both counts apply Corollary 3.1(b) at the valid sizes $3p-2$ and $3p-1$.
* **Linear combination (§3, Theorem 3.5):** With $v = 0$, the four congruences are `ha`: $1 + z - t \equiv 0$, `hb`: $u - w + s \equiv 0$, `hc`: $3 - 2u + w + z \equiv 0$, and `hd`: $u - s \equiv 0$. Then $-\text{ha} + \text{hc} + \text{hb} + \text{hd} = -(1 + z - t) + (3 - 2u + w + z) + (u - w + s) + (u - s) = t + 2 \equiv 0$, which is exact.
* **Composite induction, rank-two bounds, and Davenport (§4):** All remainder calculations ($2n + 2nk - 3 - jn \ge 4n - 3$ for $j \le 2k-2$; $n + nk - 1 - jn \ge 3n - 1 \ge 3n - 2$ for $j \le k-2$; $(2(xy)-1) - (2y-2)x = 2x - 1$) are exact.

---

### 4. Prior-art section
**Status:** One minor typographic finding; all novelty and attribution claims are accurate and properly scoped.
* The comparison with PaperLib accurately credits `davenportConstant_zmod_prod_zmod_of_dvd`, the $\gcd + \operatorname{lcm} - 1$ formula, $D(G) = D^*(G)$ for rank at most two, and the partial cases of $s$ and $\eta$.
* The novelty claim is carefully restricted to Kemnitz's conjecture / Reiher's theorem and the general rank-two formulas for $s$ and $\eta$, and explicitly framed as a search finding as of the stated date.

**Finding 2 (MINOR — Abstract, p. 1)**
* **Quoted sentence:** `"The values of the Davenport constant of rank-two groups, and several rank-two special cases of s and η, are already formalised in PaperLib (Google DeepMind); We did not find Kemnitz's conjecture..."`
* **Issue:** Capital `"We"` after a semicolon.
* **Fix:** Change `; We` to `; we`.

---

### 5. Citations and bibliography
**Status:** Clean.
* Every reference `[1]` through `[20]` is cited in the text (`[1]` in §1.1, §3; `[2]` in §1.1; `[3, 4]` in §6; `[5]` in §1.1; `[6, 7]` in §1.1, §7; `[8, 9, 10]` in §1.1; `[11]` in §6; `[12]` in §1.2; `[13, 14, 15, 16, 17]` in §1.1; `[18]` in §1.2; `[19, 20]` in §6).
* All historical attributions (Erdős–Ginzburg–Ziv 1961, Harborth 1973, Kemnitz 1983, Reiher 2007, Alon–Dubiner 1993/1995, Olson 1969, van Emde Boas 1969, Gao–Geroldinger 2006, Geroldinger–Halter-Koch Theorem 5.8.3) are accurate.