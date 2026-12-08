Category 1. Statement sheet.
1. BLOCKER. Section 1.1, Theorem 1.2: "Let 1 ≤ n | m. Then D(ℤₙ ⊕ ℤₘ) = n + m − 1, η(ℤₙ ⊕ ℤₘ) = 2n + m − 2 and s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3." The same hypothesis is used in the abstract and in the descriptions of `KemnitzRankTwo.lean` and `KemnitzDavenport.lean`. `sConst_eq`, `etaConst_eq` and `davConst_eq` all require `1 ≤ n`, `1 ≤ m` and `n ∣ m`; "1 ≤ n | m" does not give `1 ≤ m` (every n ≥ 1 divides 0). The paper’s own §5 counterexample shows the formal statement is false without it: `sConst 2 0 = 0 ≠ 1`. Add `1 ≤ m` to Theorem 1.2 and to every restatement that is identified with those three theorems.

Nothing further in this category. Theorem 1.1’s "cannot be lowered" is exactly `kemnitz_sharp` plus `kemnitzNumber_eq` for `1 ≤ n` (the corner family has size 4n−4 and no good n-subset; the constant equals 4n−3). Subsequence lengths match (`#t = n` for s and Kemnitz, `Nonempty ∧ #t ≤ exp` for η, `Nonempty` for D). Proposition 2.1’s strict `3(p−1) < |s|`, the `3 ≤ p` hypotheses, and the inequalities in Corollaries 3.1–3.3 and Theorem 3.5 match the signatures, including direction.

Category 2. Numerical constants.
2. MAJOR. Section 5: "and Lean rejects all eight, which is what the check is for" (table: "8 of 8 rejected"). The list is seven mutations: three constants, two conclusions, the non-strict Chevalley–Warning inequality, and dropping divisibility in `sConst_eq`. Either describe the eighth mutation or change both counts to 7.

3. MAJOR. Section 5, table "4 hypotheses shown necessary by a machine-checked counterexample", against the prose "Three hypotheses turned out to carry content". Only two counterexamples are given (`n ∣ m` at `(2,3)`, and `1 ≤ m` at `(2,0)`). Make the three numbers agree and name every hypothesis actually ablated.

Nothing further in this category. 993+297+333 = 1623. The displayed values match the signatures: `s = 2n+2m−3`, `η = 2n+m−2`, `D = n+m−1`, and `η(ℤₙ⊕ℤₙ) = 3n−2`. The §5 pairs all satisfy `1 ≤ n | m`. Module times 57+13+20 = 90 s agree with "about a minute and a half".

Category 3. Proofs.
4. MAJOR. Section 4: "this gives `sConst_eq` and `etaConst_eq`, hence Theorem 1.2 and Gao's relation s = η + m − 1 for these groups." Those two theorems are only the s and η parts. Delete "hence Theorem 1.2" here; the next paragraph is what completes Theorem 1.2, via `davConst_eq`.

5. MAJOR. Section 4: "The general case (`int_dav_rank_two`) extracts k − 1 short blocks as before, then one more by the square case, and applies D(ℤₖ) = k — the case n = 1 of the bound for η — to the quotients by n." "As before" points at the s-extraction (2k−1 blocks of length exactly n), not at k−1 blocks of length ≤ n, and the square case is only "by induction on the prime factorisation". The count is not given: from n+nk−1 points, after j ≤ k−2 extractions of length ≤ n at least 3n−1 ≥ 3n−2 points remain, so `η(ℤₙ⊕ℤₙ) = 3n−2` applies; the remainder has size ≥ 2n−1 for `int_dav_sq`; the k quotients then have a non-empty zero-sum subcollection. Write that invariant, and sketch the square induction as the composite induction for Kemnitz is sketched.

Nothing further in this category. The signed Chevalley–Warning reduction is right: `(p−1)^{|I|} ≡ (−1)^{|I|}`, so the solution count reduces to `S_c`. The dummy-point identity `S_c(X⁺) = S_c(X) − S_{c−1}(X)` has the correct sign, and `|X| ≥ 3p−3` is the right threshold for `X⁺`. The Lucas coefficients are 3, 2, 2, 1, 1, and the displayed one-step evaluation of `C(4p−3, 3p−3)` is correct. Both double counts in Lemma 3.4 give `−u` and `−s`. The combination `−(1−v+z−t)+(u−w+s)+(3−2u−2v+w+z)+(u−s)` is `t−v+2`, hence `t+2 ≡ 0` when `v = 0`, and `−2 ≢ 0` uses `p ≥ 3`. The composite induction and the rank-two s/η extraction bounds are exact (equality at `k = 4m−4` and `j = 2k−2`). The fibre-size ranges `[0, 2n−2]` and `[0, m+n−2]` are right, and the four cases are all impossible for both the length-`m` and the `1 ≤ length ≤ m` readings; `omega` is not hiding a false case.

Category 4. Prior art.
6. MINOR. Section 6: "To our knowledge this is the first formal proof of Kemnitz's conjecture and of the exact values of s and η for groups of rank two." The same section records exact rank-two special cases of s already in PaperLib (`C_m × C_2`, m even). Say "the general formulae for s and η", as the abstract already does. The Kemnitz/Reiher half is supported by the searches §6 records, and the Davenport comparison with PaperLib does not overclaim.

Nothing further in this category. The PaperLib statement (D for `0 < n₁ | n₂`, the gcd+lcm form, rank ≤ 2) matches the prior-art gate; the table’s special cases of s and the `η(ℤ_p²) ≤ 3p−2` bound are distinguished from the general equalities; Coq and HOL Light are disclosed as not searched exhaustively. The archives named (Mathlib, PaperLib, atlas-lean, Lean Pool, AFP, formal-conjectures, LeanAPAP) are the right primary ones.

Category 5. Citations.
7. MAJOR. Section 1.1: "Erdős, Ginzburg and Ziv [7] proved in 1961 that among any 2n − 1 integers there are n whose sum is divisible by n." [7] is Geroldinger–Halter-Koch 2006. Cite [5], the 1961 paper.

8. MAJOR. Section 1.1: "Theorem 1.2 (see [11, Theorem 5.8.3])." Repeated in §7, "a reader of [11]". [11] is Lean Pool, which has no Theorem 5.8.3. Cite [7]; the theorem number itself is the right one in Geroldinger–Halter-Koch.

9. MAJOR. Section 1.1: "In the language of zero-sum theory [8, 11], Theorem 1.1 says that the Erdős–Ginzburg–Ziv constant of ℤₙ ⊕ ℤₙ is s(ℤₙ ⊕ ℤₙ) = 4n − 3." [8] is Grynkiewicz’s Chevalley–Warning note and [11] is Lean Pool. Cite [6] and [7].

10. MAJOR. Section 1.1: "Alon and Dubiner [1] proved a linear bound and the key lemma that we recall as Corollary 3.2." The linear bound for the lattice-point problem is [2] (Combinatorica 1995), which is never cited; keep [1] for the zero-sum lemma, or cite both if the lemma is taken from [2].

11. MINOR. References [12]: "in: CADA-28, LNCS 12699, Springer, 2021, 625–635." The volume is CADE-28, not CADA-28. Pages, year and LNCS number are right.

12. MINOR. Bibliography entries [2], [3], [4], [5], [6], [19] and [20] are never cited; every [n] that does appear in the text is in the list. Cite [3] and [4] where §6 discusses the AFP entries, [19] at the Zakharov sentence, [20] in §6, and [6] where Gao’s relation is named. The named attributions that are correctly keyed — Kemnitz 1983 [10], Reiher 2007 [14], Olson 1969 [13], van Emde Boas 1969 [17], Harborth [9], Rónyai [15] — match the bibliography.