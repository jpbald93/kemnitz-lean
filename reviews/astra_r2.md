### 1. Numbered statements against the signatures

**Clean.** Theorem 1.1 is correct for \(n\ge1\). `kemnitz_sharp` supplies a bad family of length \(4n-4\); restricting it to any shorter length preserves the absence of a good \(n\)-subset. Thus “for every shorter length” is justified, including at \(n=1\), where the only shorter length is zero. Theorem 1.2 explicitly includes **both** positivity hypotheses and divisibility, as do all three signatures. Proposition 2.1 and the numbered results in §3 match the sheet, including the strict degree bound, the standing odd-prime hypothesis in §3, and the directions of the inequalities.

1. **MINOR — Abstract, summary of Theorem 1.2.** “For \(1\le n\mid m\), \(D(\mathbb Z_n\oplus\mathbb Z_m)=n+m-1\), …” The numbered theorem is fixed, but its abstract summary still omits \(1\le m\): in the Lean domain, every positive \(n\) divides zero. Use “for positive \(n,m\) with \(n\mid m\).”

### 2. Numerical constants and checks

**Clean on internal consistency.** The line counts sum to 1,623 and the module times to 90 seconds. The reported 96 declarations are consistent across §§1 and 5. All four constant formulae check, and the exhaustive-search lists contain eight pairs for \(s,\eta\) and nine for \(D\), all in the stated domain. The signatures do not independently certify the file counts, timings or Python runs.

2. **MINOR — §5, hypothesis ablation.** “The layer records those as empty cases rather than counting them as passes.” The \(p=2\) case is not empty: it asserts a zero-sum pair among five points and has a separate proof. Call these *boundary cases where the conclusion remains true*, retaining the distinction from counterexamples.

### 3. Proofs as prose

3. **MAJOR — §4, general Davenport upper bound.** “The \(k\) block sums, divided by \(n\), have a non-empty zero-sum subcollection by \(D(\mathbb Z_k)=k\).” As written, the divided block sums are **pairs**; the cyclic Davenport bound does not give a simultaneous zero sum of their two coordinates modulo \(k\). Apply it just to the **second-coordinate quotients**: the selected blocks then have total second sum divisible by \(nk\), while their first sums are already individually divisible by \(n\).

**Otherwise clean.** The support multiplicity reduces to the stated sign, adjoining the dummy point gives the stated minus sign, and the Lucas coefficients are correct even for \(p=3\), where the first coefficient vanishes modulo \(p\). In Lemma 3.4 the two complements have ambient sizes \(3p-2\) and \(3p-1\), both covered by Corollary 3.1(b). The linear combination gives \(t+2\) under \(v=0\). The composite induction, rank-two extraction bounds, four-fibre lower bounds and square Davenport induction have the required size margins.

### 4. Prior art

4. **MINOR — §6, PaperLib comparison table.** “PaperLib has the cases \(C_m\times C_2\) (\(m\) even), \((\mathbb Z/2^a)^r\), \((\mathbb Z/3)^r\) and cyclic.” In a row about **exact values**, “has the cases” reads as claiming exact evaluations for the displayed families without restrictions on \(a,r\). State the actual PaperLib conclusion for each family, distinguishing an equality from a bound or reduction and giving its parameter restrictions and declaration name.

**Novelty scope otherwise clean.** The paper concedes the general Davenport result, limits its \(s,\eta\) claim to the general formulae, identifies the archives searched and discloses incomplete coverage. That supports a qualified “to our knowledge” report, not an exhaustive priority claim; the paper makes the former. The supplied statement sheet does not independently verify the external archive contents.

### 5. Citations and bibliography

**Clean on citation coverage and the principal attributions.** All references [1]–[20] are cited and all numbered citations resolve. No discrepancy is apparent in the stated Kemnitz, Reiher, Alon–Dubiner, Olson, van Emde Boas, Gao–Geroldinger or Geroldinger–Halter-Koch attributions.