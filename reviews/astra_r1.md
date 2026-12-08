### 1. Numbered statements versus Lean

1. **BLOCKER — Theorem 1.2:** “Let \(1\le n\mid m\).” All three constant theorems require **\(1\le n,\ 1\le m,\ n\mid m\)**. Divisibility by a positive integer does not imply \(m>0\): the paper itself gives `sConst 2 0 = 0` against a claimed right-hand side of \(1\). State positivity of both moduli throughout, and require \(k\ge1\) in §4’s “let \(1\le n\) and \(m=nk\).”

2. **MINOR — Theorem 1.1:** “Let \(n\ge1\). Among any \(4n-3\) lattice points … there are \(n\) … . The number \(4n-3\) cannot be lowered.” The sharpness sentence is **exactly justified**: `kemnitz_sharp` supplies a bad family of length \(4n-4\), and `kemnitzNumber_eq` identifies the minimum, including at \(n=1\). For a literal account of the upper-bound signature, say **at least** \(4n-3\) input points, **exactly** \(n\) selected points, and note that `int_kemnitz` itself needs no positivity hypothesis (at \(n=0\) the empty selection works).

No other numbered-statement mismatch found against the supplied sheet. In particular, Proposition 2.1 uses the strict inequality in the right direction; the standing odd-prime and cardinality hypotheses in §3 give the stated congruences and positivity conclusions. The prose distinguishes exact length for \(s\), nonempty bounded length for \(\eta\), and nonemptiness alone for \(D\).

### 2. Numerical constants and checks

3. **MINOR — Abstract, §§1.2, 5:** “The development has 1 623 lines, checks in about a minute and a half on two cores.” The sums check: \(993+297+333=1623\) and \(57+13+20=90\) seconds. The second sum is not by itself a two-core wall-clock measurement; provide the timed command, build/cache conditions and log, together with the inventory underlying “96 declarations.”

4. **MAJOR — §5:** “Lean rejects all eight, which is what the check is for: it shows the statements are tight, not that they are true.” The paragraph enumerates **seven** edits (three constants, two conclusions, one strict inequality, one divisibility hypothesis), and rejection of an unchanged proof after an edit does **not** show that the edited statement is false. List all eight with their targets and distinguish proof-sensitivity tests from tightness results established by counterexamples or minimum-value theorems.

5. **MAJOR — §5:** “4 hypotheses shown necessary by a machine-checked counterexample”; “Three hypotheses turned out to carry content.” The prose actually identifies **two** necessary hypotheses, \(n\mid m\) and \(1\le m\), and separately two dispensable boundary restrictions. Reconcile the counts by listing each theorem–hypothesis pair and its counterexample, or correct the totals.

6. **MINOR — §5:** “This check … is the one numbered claim of the paper that does not rest on the kernel.” The enumeration is not a numbered theorem, and other numerical claims, including timing and archive sizes, are not kernel results either. Call it an independent empirical check and supply its script and per-pair output; the eight listed \(s,\eta\) pairs and nine \(D\) pairs all satisfy the corrected hypotheses, but the statement sheet does not certify a run on those pairs.

No error found in the values \(2n+2m-3,\ 2n+m-2,\ n+m-1\), or the diagonal value \(3n-2\), for the positive moduli specified by Lean.

### 3. Proofs as prose

7. **MINOR — §§2, 4:** “Their degrees add up to \(3(p-1)\)”; “have degree sum \(2p-2\).” These are **upper bounds**, not necessarily equalities: a coordinate can vanish identically. Replace “add up to” by “add up to at most” in both Chevalley–Warning applications; the required strict inequality still follows.

8. **MINOR — §3, proof of Corollary 3.3(b):** “A fixed \(m\)-subset lies in \(C(|X|-m,r-m)\) subsets of size \(r\).” Qualify the identity by \(m\le r\le |X|\), as holds in every application here. In particular, if \(m>r\), natural-number subtraction in Lean gives \(r-m=0\), and the displayed binomial expression need not count supersets.

9. **MINOR — §4, upper bound for \(\eta\):** “The \(m\) chosen points cannot all be copies of the origin.” They can all have value zero if an original point was zero. Say they cannot all be **newly adjoined indices**, since there are only \(m-1\) of those; deleting the new indices preserves the sum and leaves between one and \(m\) original indices.

10. **MAJOR — §4, Davenport constant:** “The square case (`int_dav_sq`) is by induction on the prime factorisation.” Unlike the Kemnitz induction, this needs blocks of **variable** length, and the sentence omits how to get enough blocks when the short-block bound stops applying. For modulus \(ab\), extract \(2b-2\) nonempty blocks of length at most \(a\) using \(\eta(C_a^2)=3a-2\), leaving at least \(2a-1\) points; extract one last block by \(D(C_a^2)\), then apply \(D(C_b^2)\) to the \(2b-1\) pairs of quotient sums and take the union.

11. **MINOR — §4, lower bounds:** “This gives `sConst_eq` and `etaConst_eq`, hence Theorem 1.2.” These give only the \(s,\eta\) parts; the next paragraph supplies \(D\). For the finite case analysis, it would also suffice to note that a positive second-coordinate sum divisible by \(m\) forces all \(m\) selected points into the row with second coordinate one, while sum zero confines them to the other row; within either row there are fewer than \(n\) ones in the first coordinate.

No further proof error found in the support count and reduction modulo \(p\), dummy-point identity, Lucas coefficients (including at \(p=3\)), either count in Lemma 3.4, or the combination in Theorem 3.5: before substituting \(v=0\) it gives \(t+2-v\equiv0\). The composite Kemnitz extraction and the rank-two \(s\) extraction have enough points at their last steps; the general Davenport extraction likewise leaves at least \(2n-1\) points for its last block.

### 4. Prior art and novelty

12. **MAJOR — Abstract and §6:** “Kemnitz's conjecture, Reiher's theorem and the general rank-two values of \(s\) and \(\eta\) are not [formalised]”; “the first formal proof … of the exact values of \(s\) and \(\eta\) for groups of rank two.” The recorded search supports a **qualified search finding** for Kemnitz and the **uniform formulas for all positive \(n\mid m\)**, not categorical absence or priority for individual rank-two values. Use that scope in both places; preserve the explicit credit for PaperLib’s Davenport theorem and special cases, distinguishing its reported prime-square \(\eta\) **upper bound** from an exact value.

13. **MINOR — §6:** “PaperLib … all zero-sum modules read”; “Rocq/Coq and HOL Light were not searched exhaustively.” The named Lean collections and Isabelle AFP are relevant, and the limitation is appropriate, but the statement sheet contains no external signatures or search evidence with which to verify completeness or the precise PaperLib comparison. Supply pinned links and hypotheses for the overlapping results and the search manifest; also escape the divisibility bars in the two Markdown table rows so their status cells render correctly.

### 5. Citations and bibliography

14. **MAJOR — §1.1:** “Erdős, Ginzburg and Ziv [7]”; “In the language of zero-sum theory [8, 11]”; “see [11, Theorem 5.8.3].” The EGZ paper is **[5]**, the Gao–Geroldinger survey and Geroldinger–Halter-Koch book are **[6, 7]**, and the intended theorem locator is **[7, Theorem 5.8.3]**; [11] is Lean Pool. Correct the corresponding book reference in §7 as well, retaining [8] where the intended source is Grynkiewicz’s variant.

15. **MINOR — §§1.1, 6 and References:** “Alon and Dubiner [1] proved a linear bound and the key lemma”; “the Isabelle Archive of Formal Proofs … Zakharov's asymptotic theorem.” Every bracketed number used in the text has an entry, but **[2], [3], [4], [5], [6], [19], [20]** have no numbered citation as printed. Cite [1] for the planar lemma, place [2] with the higher-dimensional linear bound, cite [3,4] for the AFP entries and [19,20] for Zakharov and PaperLib, and use [11] for Lean Pool after correcting finding 14.

16. **MINOR — §1.3:** “The references in §6 name the papers that prove them.” Section 6 is the formal-library comparison, not the sourcing of all the classical results. Point to the mathematical citations in §§1–4 and the bibliography instead; no conflicting attribution was found for Kemnitz (1983), Reiher (2007), the Alon–Dubiner lemma (1993), or the rank-two Davenport value credited to Olson and van Emde Boas (1969).

17. **MINOR — References [12]:** “in: CADA-28.” Correct the venue to **CADE-28**.