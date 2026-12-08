# Referee report, second round: *Kemnitz's conjecture in Lean 4*

I checked the text against the statement sheet in the order requested. Earlier-round items that are now fixed are not repeated.

---

## 1. Numbered statements against the Lean signatures

**Theorem 1.1 against `int_kemnitz`, `kemnitz_sharp` and `kemnitzNumber_eq`: substantively correct.**
- `kemnitzNumber_eq` gives the sInf of the admissible lengths. Every L < 4n − 3 is therefore inadmissible, and 4n − 3 itself is admissible.
- So "for every shorter length there are families with no such n" is exactly what the constant theorem says.
- `kemnitz_sharp` supplies the witness at length 4n − 4.
- The direction of the inequality and the exact length `#t = n` match.

**Theorem 1.2 body: matches the hypotheses of `sConst_eq`, `etaConst_eq` and `davConst_eq`.** These are 1 ≤ n, 1 ≤ m and n ∣ m.

**Remaining findings in this category:**

**1. MAJOR — Abstract.** "for 1 ≤ n | m, D(ℤₙ ⊕ ℤₘ) = n + m − 1, η(ℤₙ ⊕ ℤₘ) = 2n + m − 2 and s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3"
- "1 ≤ n | m" admits m = 0, since n ∣ 0.
- §5 itself exhibits the failure there: `sConst 2 0 = 0 ≠ 1`.
- The essential hypothesis is m ≥ 1. Given m ≥ 1 and n ∣ m, the hypothesis 1 ≤ n is actually redundant, because 0 ∣ m forces m = 0.
- **Fix:** write "for 1 ≤ n, 1 ≤ m, n | m" (or "for m ≥ 1 and n | m"), as in Theorem 1.2.

**2. MINOR — Theorem 1.1.** "there are exactly n whose coordinate sums are both divisible by n"
- This reads as "the number of such points is exactly n".
- The Lean statement asserts the existence of a subfamily of size exactly n.
- **Fix:** "there are n of them (a subfamily of size exactly n) whose coordinate sums are both divisible by n".
- Optionally also note that the first sentence holds without n ≥ 1, since `int_kemnitz` has no such hypothesis; only the sharpness half uses it.

**3. MINOR — §1.2.** "Since every sequence over ℤₙ ⊕ ℤₘ lifts to integer pairs, these are the usual constants."
- `sConst` and `etaConst` use the length m, not exp(ℤₙ ⊕ ℤₘ) = lcm(n, m).
- They therefore coincide with s and η only when n ∣ m. §5's (2,3) example shows the divergence.
- **Fix:** add "when n ∣ m (so that exp = m)".

**4. MINOR — Abstract and §3.** "the lemma of Alon and Dubiner that 3p points of Fₚ² with zero sum contain p with zero sum"
- `alon_dubiner` carries the hypothesis 3 ≤ p.
- **Fix:** add "for odd p", or "for p ≥ 3".

---

## 2. Numerical constants

**Checked and correct:**
- 993 + 297 + 333 = 1623.
- 57 + 13 + 20 = 90 s, which is about a minute and a half.
- 2n + 2m − 3, 2n + m − 2, n + m − 1 and 3n − 2 = etaConst n n.
- The relations η = D + n − 1, s = D + n + m − 2 and s = η + m − 1.
- The (2,3) counterexample: 2n + 2m − 3 = 7, and the defining set is empty.
- The (2,0) counterexample.
- The p = 3 six-point counterexample is consistent. Example: (1,0), (1,0), (0,1), (0,1), (1,1), (1,1) gives S₀ = 1.
- The brute-force pairs are all within the theorem's hypotheses, and the values they predict are the stated ones.

**5. MINOR — §1.2 against §5.** "The five headline statements" against "axioms, 12 headline theorems"
- The two counts disagree, and the 12 are never identified.
- **Fix:** list the 12, for example by pointing to the statement-sheet rows, or reconcile the two counts.

**6. MINOR — §5 table.** "8 bridges added and checked, including sConst n n = kemnitzNumber n"
- Only one bridge is named, in the text and in the statement sheet.
- **Fix:** name all eight, or point to where they are listed.

**7. MINOR — §6.** "the Isabelle Archive of Formal Proofs [3, 4] (993 entries"
- The entry count equals the line count of `Kemnitz.lean`, which looks like a transcription slip.
- **Fix:** re-check the figure against `SCOUT.md`.

**8. MINOR — §5.** "it is the paper's one computational (rather than kernel) result"
- The p = 3 counterexample to the non-strict version of Proposition 2.1 is also a non-kernel computational claim. It is "constructed, not formalised".
- **Fix:** say "two computational results", or call the counterexample a hand/computer construction outside the kernel.

---

## 3. The proofs as prose

**Clean. I found no gap.** Each step below was checked:
- **Chevalley–Warning / Proposition 2.1:** degree sum 3(p − 1) < |X|, the support fibres, and (p − 1)^{|I|} ≡ (−1)^{|I|}.
- **Sign expansions** of S₀ and S₋₁ for odd p.
- **Dummy-point identity:** S_c(X⁺) = S_c(X) − S_{c−1}(X), with the |X| ≥ 3p − 3 threshold.
- **Corollaries 3.1 and 3.2.**
- **Binomial coefficients** C(3p − 2, 2p − 2), C(3p − 3, 2p − 3), C(2p − 2, p − 2), C(2p − 3, p − 3). The Lucas values are 3, 2, 2, 1, 1, and the range m ≤ r needs p ≥ 3.
- **Lemma 3.4:** both complementations (sizes 3p − 2 and 3p − 1, giving 2p-subsets) and the identification of the B-count with s.
- **Theorem 3.5:** (u − w + s) + (3 − 2u + w + z) + (u − s) − (1 + z − t) = t + 2.
- **Extraction arithmetic** in the composite Kemnitz, rank-two s, square-D and rank-two D inductions.
- **The omega case analysis** of the s and η lower bounds, where n ≤ m excludes 2m.
- **The Davenport argument**, including D(ℤₖ) ≤ k as η(ℤ₁ ⊕ ℤₖ).

**9. MINOR — §3 notation.** "w = ρ_{2p−1}(X), z = ρ_{2p}(X), s = ρ_{3p−1}(X), t = ρ_{3p}(X)"
- `s` and `t` already denote the constant s(G) and the Finset variables in the quoted Lean.
- In §4, m is reused for the embedding length ("{1, …, m} … for m ≤ 4n − 4") before it becomes the second modulus.
- **Fix:** rename these, for example to ρ₃₋ and ρ₃, and use L in §4.

**10. MINOR — §3, Lemma 3.4.** The brief asks about "two double counts", but there is a single double count, evaluated two ways.
- The text is correct as written.
- **Fix:** none needed. I flag this only so the cover letter does not repeat the phrase.

---

## 4. Prior art

**11. MAJOR — §6 table.** Row "Kemnitz's conjecture and Reiher's theorem | **not found** in any archive searched"
- The adjacent row says PaperLib has s for (ℤ/2^a)^r and (ℤ/3)^r.
- If those include r = 2, PaperLib contains Kemnitz's conjecture for n = 2^a and n = 3.
- PaperLib's η(ℤ_p²) ≤ 3p − 2 is also the η-half of the prime case.
- The bold "not found" therefore overclaims.
- **Fix:** state which special cases PaperLib already covers, and restrict "not found" (and the §6 closing claim) to the general conjecture for all n and to Reiher's theorem for all primes.

**12. MINOR — §6.** "Our §4 is therefore an independent proof of a theorem that is already in a formal library, and we claim nothing for it."
- §4 also contains all moduli, the lower bound, and rank-two s and η, which are exactly the parts claimed as new.
- **Fix:** "The Davenport paragraph of §4 (`KemnitzDavenport.lean`) is therefore…".

**13. MAJOR — Header against §5 and §6.** "no public repository or upload exists yet" against "the logs and scripts are in the deposit", "the deposit's `NUMBERS.md`", "`SCOUT.md`" and "a short Python program in the archive"
- The search claims and the brute-force check are supported only by an artefact that, by the header's own statement, does not exist publicly.
- **Fix:** either deposit the material and give a locator, or say "will be deposited" and remove the present-tense claims.

**14. MINOR — §6 archives.** atlas-lean, `formal-conjectures` and LeanAPAP are named without a reference or URL. The AFP is cited via two specific entries [3, 4] rather than as the archive.
- **Fix:** add references or URLs for these archives, and cite the AFP itself separately from the two entries.

**15. MINOR — Abstract.** "…already formalised in PaperLib (Google DeepMind); We did not find…"
- **Fix:** use a lowercase "we" after the semicolon.

The closing claim, "to our knowledge the first formal proof of Kemnitz's conjecture and of the general formulae for s and η of rank-two groups — a search finding", is otherwise supported by §6 once finding 11 is applied. The archive list is reasonable, and Rocq/HOL Light are honestly marked as not searched exhaustively.

---

## 5. Citations and bibliography

**Every [n] cited in the text appears in the list, and every entry in the list is cited.**

**These attributions and bibliographic data are correct:**
- Kemnitz, Ars Combin. 16-B (1983).
- Reiher, Ramanujan J. 13 (2007).
- Alon–Dubiner, Erdős-80 volume (1993), and Combinatorica 15 (1995).
- Olson, J. Number Theory 1 (1969), part II.
- van Emde Boas, ZW-1969-007.
- Gao–Geroldinger, Expo. Math. 24 (2006).
- Harborth (1973).
- Rónyai (2000).
- Savchev–Chen (2005).
- EGZ (1961).
- Lean (CADE-28) and Mathlib (CPP 2020).

**16. MINOR — Theorem 1.2.** "(see [7, Theorem 5.8.3])"
- Please verify that this theorem in Geroldinger–Halter-Koch also contains the value of D. My recollection is that 5.8.3 gives s and η for rank two.
- **Fix:** if D is not in 5.8.3, cite its location in [7] separately, alongside [13, 17].

**17. MINOR — References.** [3] and [4] (Ramos et al.) sit between Alon and Erdős.
- The list is otherwise alphabetical.
- **Fix:** move them to the R position and renumber.

---

## 6. Further minor findings

**18. MINOR — §5.** "Two hypotheses carry content"
- This suggests the remaining hypotheses are vacuous, but most were simply not ablated.
- **Fix:** "Two hypotheses were ablated with machine-checked counterexamples". Also replace the internal jargon "the layer" (and "three-family review" in the header) with plain descriptions.

**19. MINOR — Abstract.** "on this two-core machine"
- "this" has no referent in a paper.
- **Fix:** give the processor model and memory, or say "on a two-core machine".