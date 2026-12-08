You are refereeing a mathematics paper for a formalisation series. The paper reports a Lean 4 /
Mathlib formalisation of Kemnitz's conjecture (Reiher's theorem) and of the Davenport, eta and
Erdos-Ginzburg-Ziv constants of finite abelian groups of rank at most two. It has been reframed
after a prior-art gate found that PaperLib (Google DeepMind) already formalises the Davenport
constant of rank-two groups. This is a SECOND-ROUND read of a revised text: a previous round has
already been applied (hypotheses of Theorem 1.2, mutual consistency of the counts in section 5, the
civil Davenport square case, the citation numbering, the scope of the novelty claims). Report only
findings that are still present in the text below; say explicitly if a category is clean.

Read the paper and the statement sheet below and report FINDINGS ONLY — do not rewrite the paper.
For each finding give: a number, a severity (BLOCKER = the paper is false or a cited result does
not match the code; MAJOR = a claim is misleading, a constant or citation is wrong, or a proof
paragraph has a real gap; MINOR = wording, notation, or a missing qualifier), the section and the
quoted sentence, and the concrete fix in one or two sentences.

Check in this order, and say explicitly if you find nothing in a category:
1. Every numbered statement against the Lean signature in the statement sheet. Does the prose say
   exactly what the Lean says, including hypotheses (1 <= n, n | m, 3 <= p, the strict
   inequality 3(p-1) < |s|, the exact length #t = n versus #t <= n), and the direction of every
   inequality? In particular: Theorem 1.1 says "the number 4n-3 cannot be lowered" — is that
   exactly what kemnitz_sharp + kemnitzNumber_eq say? Theorem 1.2 is stated for 1 <= n | m — is
   that the hypothesis of sConst_eq, etaConst_eq, davConst_eq?
2. Numerical constants: 1623 lines (993 + 297 + 333), 96 declarations, "checks in about a minute
   and a half on two cores", the values s(Zn+Zm)=2n+2m-3, eta=2n+m-2, D=n+m-1, eta(Zn+Zn)=3n-2,
   the brute-force pairs listed in section 5.
3. The proofs as prose: any step that is wrong, unjustified, or that proves something different
   from the statement (the signed Chevalley-Warning argument and the reduction modulo p; the
   dummy-point identity S_c(X+) = S_c(X) - S_c-1(X); the Lucas-theorem step with coefficients
   3,2,2,1,1; Lemma 3.4's two double counts; the linear_combination -ha + hc + hb + hd step in
   Theorem 3.5; the induction for composite n; the rank-two upper bound and the omega case
   analysis in the lower bound; the Davenport argument).
4. The prior-art section: is the comparison with PaperLib accurate and complete; does any sentence
   still overclaim novelty; is the claim "to our knowledge the first formal proof of Kemnitz's
   conjecture and of the exact values of s and eta for rank two" supported by what section 6
   records; are the archives listed the right ones?
5. Citations and bibliography: every [n] cited appears in the list and vice versa; the
   attributions (Kemnitz 1983, Reiher 2007, Alon-Dubiner 1993, Olson 1969, van Emde Boas 1969,
   Gao-Geroldinger 2006, Geroldinger-Halter-Koch Thm 5.8.3) are right.

The Lean signatures are given verbatim in the statement sheet; treat them as ground truth. The
Lean code itself is not included: judge the prose against those signatures.

--- PAPER ---

# Kemnitz's conjecture in Lean 4: Reiher's theorem and the zero-sum constants of finite abelian groups of rank at most two

*Final version, 2026-12-08. Build, gate, axiom audit, statement mutation, hypothesis ablation, non-vacuity and three-family review applied; the numbers come from Lean 4 with Mathlib at the pinned commit `1ccd71f89c`; no public repository or upload exists yet.*

## Abstract

Kemnitz conjectured in 1983 that among any 4n − 3 lattice points in the plane there are n whose centroid is a lattice point, and that the bound is optimal. Reiher proved the conjecture in 2003–2007 by combining the Chevalley–Warning theorem with a sequence of double-counting congruences. We give a complete formal proof of Kemnitz's conjecture in Lean 4 with Mathlib, following Reiher's argument, together with the matching lower bound. Building on it, and on Mathlib's Erdős–Ginzburg–Ziv theorem, we formalise the values of the Davenport constant, of the constant η and of the Erdős–Ginzburg–Ziv constant for every finite abelian group of rank at most two: for 1 ≤ n | m, D(ℤₙ ⊕ ℤₘ) = n + m − 1, η(ℤₙ ⊕ ℤₘ) = 2n + m − 2 and s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3, with the extremal sequences. On the way we formalise a signed counting form of the Chevalley–Warning theorem, the lemma of Alon and Dubiner that 3p points of Fₚ² with zero sum contain p with zero sum, and Gao's relation s(G) = η(G) + exp(G) − 1 for these groups. Reiher's auxiliary variable is implemented by adjoining a dummy zero point, and one of his congruences, which he describes as analogous to another, comes directly from the residue class −1. The development has 1 623 lines, checks in about a minute and a half on this two-core machine (57 s, 13 s and 20 s for the three modules, Mathlib prebuilt at the pin), and uses only the standard axioms. The values of the Davenport constant of rank-two groups, and several rank-two special cases of s and η, are already formalised in PaperLib (Google DeepMind); We did not find Kemnitz's conjecture, Reiher's theorem or the general rank-two values of s and η in any of the archives we searched, and we say in §6 what a search can and cannot establish. We claim no priority over the mathematics.

## 1. Introduction

### 1.1 The theorems

Erdős, Ginzburg and Ziv [5] proved in 1961 that among any 2n − 1 integers there are n whose sum is divisible by n. Harborth [9] asked for the analogue in dimension d, and Kemnitz [10] conjectured that in the plane the answer is 4n − 3.

**Theorem 1.1** (Kemnitz's conjecture; Reiher [14]). *Let n ≥ 1. Among any at least 4n − 3 lattice points (a₁, b₁), (a₂, b₂), … ∈ ℤ², repetitions allowed, there are exactly n whose coordinate sums are both divisible by n. The number 4n − 3 cannot be lowered: for every shorter length there are families with no such n.*

The lower bound is the family consisting of the four corners of the unit square, each taken n − 1 times; Kemnitz also observed that the set of n satisfying the conjecture is closed under multiplication, so that it suffices to treat primes. Alon and Dubiner [1] proved a linear bound and the key lemma that we recall as Corollary 3.2; Rónyai [15] proved the bound 4p − 2 for primes; and Reiher [14] proved the conjecture in a short paper by combining the Chevalley–Warning theorem with a sequence of counting congruences (see also [16] for another proof and [8] for a variant of Reiher's argument); the higher-dimensional continuation is [2].

In the language of zero-sum theory [6, 7], Theorem 1.1 says that the Erdős–Ginzburg–Ziv constant of ℤₙ ⊕ ℤₙ is s(ℤₙ ⊕ ℤₙ) = 4n − 3. Here, for a finite abelian group G, s(G) is the least ℓ such that every sequence of ℓ elements of G has a subsequence of length exp(G) with sum zero, η(G) is the least ℓ such that every sequence of ℓ elements has a non-empty subsequence of length at most exp(G) with sum zero, and the Davenport constant D(G) is the least ℓ such that every sequence of ℓ elements has a non-empty subsequence with sum zero. Every finite abelian group of rank at most two is ℤₙ ⊕ ℤₘ with n ≥ 1, m ≥ 1 and n | m, and for these groups all three constants are known.

**Theorem 1.2** (see [7, Theorem 5.8.3]). *Let n ≥ 1 and m ≥ 1 with n | m. Then D(ℤₙ ⊕ ℤₘ) = n + m − 1, η(ℤₙ ⊕ ℤₘ) = 2n + m − 2 and s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3.*

The value of D is due to Olson [13] and van Emde Boas [17]; the upper bound for s rests on Theorem 1.1.

### 1.2 What is formalised

Both theorems are formalised in Lean 4 [12] with Mathlib [18], together with Reiher's intermediate congruences and the counts they rest on. The development is three files, 1 623 lines, 96 declarations:

* `Segre/Kemnitz.lean` (993 lines) — the signed Chevalley–Warning count, Reiher's congruences, Theorem 1.1 for all moduli, its lattice form, the lower bound and the constants s(ℤₙ ⊕ ℤₙ) = 4n − 3 and η(ℤₙ ⊕ ℤₙ) = 3n − 2;
* `Segre/KemnitzRankTwo.lean` (297 lines) — s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3 and η(ℤₙ ⊕ ℤₘ) = 2n + m − 2 for n ≥ 1, m ≥ 1 and n | m, with the extremal sequences and Gao's relation;
* `Segre/KemnitzDavenport.lean` (333 lines) — D(ℤₙ ⊕ ℤₘ) = n + m − 1 for n ≥ 1, m ≥ 1 and n | m, and the relations η = D + n − 1 and s = D + n + m − 2.

The five headline statements, in the order of the paper, are these, quoted from the tree at the pin.

*From `Segre/Kemnitz.lean:726`:*

```lean
theorem int_kemnitz (a b : ι → ℤ) (hs : 4 * n - 3 ≤ #s) :
    ∃ t ⊆ s, #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
```

*From `Segre/Kemnitz.lean:918`:*

```lean
theorem kemnitzNumber_eq (hn : 1 ≤ n) : kemnitzNumber n = 4 * n - 3 := by
```

*From `Segre/KemnitzRankTwo.lean:232`:*

```lean
theorem sConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : sConst n m = 2 * n + 2 * m - 3 := by
```

*From `Segre/KemnitzRankTwo.lean:260`:*

```lean
theorem etaConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : etaConst n m = 2 * n + m - 2 := by
```

*From `Segre/KemnitzDavenport.lean:296`:*

```lean
theorem davConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : davConst n m = n + m - 1 := by
```

The constants are defined as infima of admissible lengths, with an element of ℤₙ ⊕ ℤₘ represented by an integer pair:

*From `Segre/KemnitzRankTwo.lean:220`:*

```lean
noncomputable def sConst (n m : ℕ) : ℕ :=
  sInf {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), #t = m ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
    (m : ℤ) ∣ ∑ i ∈ t, b i}
```

and `etaConst` replaces `#t = m` by `t.Nonempty ∧ #t ≤ m`. Since every sequence over ℤₙ ⊕ ℤₘ lifts to integer pairs, these are the usual constants.

We also give the forms with values in (ℤ/n)² and in ℤₙ ⊕ ℤₘ (`zmod_kemnitz`, `zmod_rank_two`), Reiher's formulation with a set of lattice points and an integral centroid (`lattice`), the constant η(ℤₙ ⊕ ℤₙ) = 3n − 2 (`etaNumber_eq`), and Gao's relation s = η + exp − 1 for rank two (`sConst_eq_etaConst_add`). The case n = 1 of Theorem 1.2 gives back s(ℤₘ) = 2m − 1 and η(ℤₘ) = m.

### 1.3 What is not claimed

We claim no priority over the mathematics: every theorem in this paper is classical, and the bibliography names the papers that prove them, while §6 records what is already formalised where. What is new is the formalisation, and it is not new in every part — see §6. The formalisation says nothing about the inverse problems for s and η, about rank three or higher, or about the Alon–Dubiner bounds in dimension d ≥ 3.

## 2. Setup and the exact statements

Fix a prime p and a family a : ι → Fₚ²; sequences are indexed families, so repeated values are allowed throughout. For a finite set X ⊆ ι and k ∈ ℕ write

```
ρ_k(X) = #{I ⊆ X : |I| = k, Σ_{i∈I} a_i = 0},        S_c(X) = Σ_{I ⊆ X, |I| ≡ c (p), Σ_I a_i = 0} (−1)^{|I|} ∈ Fₚ.
```

These are `zs a X k` and `sgn a X c` in the formalisation.

**Proposition 2.1** (`sgn_eq_zero`). *If |X| > 3(p − 1), then S_c(X) = 0 for every c ∈ Fₚ.*

The proof takes variables xᵢ (i ∈ X) and the polynomials Σ xᵢ^{p−1} − c, Σ a′ᵢxᵢ^{p−1} and Σ a″ᵢxᵢ^{p−1}, where aᵢ = (a′ᵢ, a″ᵢ). Their degrees add up to at most 3(p − 1) < |X|, so by the Chevalley–Warning theorem — in Mathlib, `char_dvd_card_solutions_of_fintype_sum_lt` — the number of common zeros is divisible by p. Since x^{p−1} is 1 or 0 according as x ≠ 0 or x = 0, a point x is a common zero if and only if its support I satisfies |I| ≡ c and Σ_I aᵢ = 0, and exactly (p − 1)^{|I|} points have support I. The number of common zeros is therefore Σ (p − 1)^{|I|} over those I, and reducing modulo p gives S_c(X).

Formally, the count of the points with support I is a product over X (`card_supp_eq`), and the count of the common zeros is a sum over the fibres of the support map (`card_solutions`). Grouping the subsets by size and enumerating the sizes k < 4p in a residue class (`sum_range_residue`) gives, for odd p and |X| < 4p,

```
S_0(X) = 1 − ρ_p(X) + ρ_{2p}(X) − ρ_{3p}(X),      S_{−1}(X) = ρ_{p−1}(X) − ρ_{2p−1}(X) + ρ_{3p−1}(X) − ρ_{4p−1}(X),
```

which are `sgn_zero_eq` and `sgn_neg_one_eq`. Reiher also uses a system with one extra variable y added to the first polynomial. We implement it by adjoining a point: let X⁺ be X together with a new index carrying the value 0 ∈ Fₚ² (`ext0`, on `Option ι`). Splitting the subsets of X⁺ according to whether they contain the new index gives

```
S_c(X⁺) = S_c(X) − S_{c−1}(X)        (`sgn_ext0`),
```

so Proposition 2.1 for X⁺ gives S₀(X) = S−₁(X) as soon as |X| ≥ 3p − 3.

## 3. Reiher's argument

Let p ≥ 3 be prime and |X| = 4p − 3. All congruences are in Fₚ, and the numbering is Reiher's [14].

**Corollary 3.1** (Corollaries 2.2–2.4). *(a) If |J| = 3p − 3, then 1 − ρ_{p−1}(J) − ρ_p(J) + ρ_{2p−1}(J) + ρ_{2p}(J) ≡ 0. (b) If 3p − 2 ≤ |J| ≤ 3p − 1, then 1 − ρ_p(J) + ρ_{2p}(J) ≡ 0; if moreover ρ_p(J) = 0, then ρ_{2p}(J) ≡ −1.*

These are `cor22`, `cor23` and `cor24`. Part (a) is S₀(J) = S−₁(J) written out, the terms with k ≥ 3p − 1 vanishing; part (b) is S₀(J) = 0 with the same expansion.

**Corollary 3.2** (Alon–Dubiner [1]; Reiher, Corollary 2.5). *If |J| = 3p and Σ_J aᵢ = 0, then ρ_p(J) > 0.*

This is `alon_dubiner`. Otherwise remove one element: the remaining 3p − 1 points still have no zero-sum p-subset, so by Corollary 3.1(b) they have a zero-sum 2p-subset T, and J \ T is a zero-sum p-subset of J.

From now on |X| = 4p − 3, and we abbreviate u = ρ_{p−1}(X), v = ρ_p(X), w = ρ_{2p−1}(X), z = ρ_{2p}(X), s = ρ_{3p−1}(X), t = ρ_{3p}(X).

**Corollary 3.3** (Corollaries 2.6 and 2.7). *(a) 1 − v + z − t ≡ 0 and u − w + s ≡ 0. (b) 3 − 2u − 2v + w + z ≡ 0.*

These are `cor26` and `cor27`. In (a) the first congruence is S₀(X) = 0 and the second is S−₁(X) = 0, both by Proposition 2.1, with ρ_{4p−1}(X) = 0. Reiher states the second congruence as analogous to the first; with the signed form it is simply the residue class −1. For (b), sum Corollary 3.1(a) over all (3p − 3)-subsets of X. For m ≤ r ≤ |X|, a fixed m-subset lies in C(|X| − m, r − m) subsets of size r (`card_supersets`); the identity is used only in that range, so

```
Σ_{|I| = r} ρ_m(I) = C(|X| − m, r − m) ρ_m(X)        (`sum_zs_powersetCard`),
```

and the sum equals C(4p − 3, 3p − 3) − C(3p − 2, 2p − 2)u − C(3p − 3, 2p − 3)v + C(2p − 2, p − 2)w + C(2p − 3, p − 3)z. One step of Lucas' theorem — Mathlib's `Choose.choose_modEq_choose_mod_mul_choose_div_nat` — gives the coefficients 3, 2, 2, 1, 1 modulo p; for instance 4p − 3 = 3p + (p − 3) and 3p − 3 = 2p + (p − 3), so C(4p − 3, 3p − 3) ≡ C(p − 3, p − 3)·C(3, 2) = 3.

**Lemma 3.4** (Reiher, Lemma 3.1). *If v = 0, then u ≡ s.*

This is `lemma31`. Count the pairs (A, B) of disjoint subsets of X with |A| = p − 1, |B| = p − 2, Σ_A aᵢ = 0 and Σ_B aᵢ = Σ_X aᵢ. For a fixed A, complementation in X − A (`card_filter_compl`) turns the admissible B into the zero-sum 2p-subsets of X − A, a set of 3p − 2 points without zero-sum p-subsets; by Corollary 3.1(b) there are ≡ −1 of them, so the count is ≡ −u. For a fixed B, complementation in X − B turns the admissible A into the zero-sum 2p-subsets of X − B, again ≡ −1 of them; and complementation in X shows that the number of admissible B is s. So the count is also ≡ −s.

**Theorem 3.5** (Reiher [14]). *If p ≥ 3 is prime and |X| = 4p − 3, then ρ_p(X) > 0.*

This is `reiher`. Suppose v = 0. Subtracting the first congruence of Corollary 3.3(a) from the sum of the second one, of Corollary 3.3(b) and of u − s ≡ 0 (Lemma 3.4) gives t + 2 ≡ 0, so t ≡ −2 ≢ 0; in Lean this is `linear_combination -ha + hc + hb + hd`. So X has a zero-sum 3p-subset, which by Corollary 3.2 contains a zero-sum p-subset, contradicting v = 0.

## 4. All moduli, the lower bound and the groups of rank two

For p = 2 the statement follows from the box principle: among five points of F₂² two coincide, and their sum is zero (`kemnitz_two`). Together with Theorem 3.5 this gives the case of a prime modulus in (ℤ/p)² (`zmod_prime`) and in ℤ² (`int_prime`). The general case is by induction on the prime factorisation (`Nat.prime_composite_induction`), as in Mathlib's proof of the Erdős–Ginzburg–Ziv theorem: from 4mn − 3 points one extracts 4m − 3 disjoint n-subsets whose sums are divisible by n in both coordinates (after k ≤ 4m − 4 extractions at least 4n − 3 points remain), applies the theorem for m to the quotients of their sums by n, and takes the union of the m chosen subsets (`int_kemnitz`).

For the lower bound, let the index set be {0,1,2,3} × {1, …, n − 1} and give (j, ·) the j-th corner of the unit square (`cornerX`, `cornerY`). If n of these points have both coordinate sums divisible by n, then each coordinate sum, being a number of points between 0 and n, is 0 or n; so either none or all of the chosen points have first coordinate 1, and likewise for the second coordinate. Hence all chosen points are the same corner, of which there are only n − 1 (`kemnitz_sharp`). With an embedding of {1, …, m} into the index set for m ≤ 4n − 4 this gives `kemnitzNumber_eq`. The constant η(ℤₙ ⊕ ℤₙ) = 3n − 2 follows in the usual way: adding n − 1 copies of the origin to 3n − 2 points and applying Theorem 1.1 gives a non-empty zero-sum subfamily of at most n of the original points (`int_eta`), and the points (1,0), (0,1), (1,1), each taken n − 1 times, show that 3n − 2 is optimal (`eta_sharp`).

Now let n ≥ 1 and k ≥ 1, and put m = nk. An element of ℤₙ ⊕ ℤₘ is represented by an integer pair (a, b), and a subfamily has sum zero if and only if n | Σ a and m | Σ b.

*Upper bound for s* (`int_rank_two`), for m = nk with k ≥ 1. Given 2n + 2m − 3 points, extract 2k − 1 disjoint n-subsets whose sums are divisible by n in both coordinates; this is possible by Theorem 1.1, since after j ≤ 2k − 2 extractions at least 2n + 2nk − 3 − jn ≥ 4n − 3 points remain. Apply the Erdős–Ginzburg–Ziv theorem for the modulus k (Mathlib's `Int.erdos_ginzburg_ziv`) to the quotients by n of the second coordinate sums of the 2k − 1 blocks: k of the blocks have quotient sum divisible by k, and their union has nk = m points, first coordinate sum divisible by n and second coordinate sum divisible by nk.

*Upper bound for η* (`int_eta_rank_two`). Add m − 1 copies of the origin to 2n + m − 2 points and apply the bound for s: the m chosen points cannot all be the m − 1 adjoined indices, so deleting the adjoined ones leaves between one and m original points with the same sum.

*Lower bounds* (`rank_two_sharp`, `eta_rank_two_sharp`). For s take (0,0) and (0,1) each m − 1 times and (1,0) and (1,1) each n − 1 times, 2n + 2m − 4 points in all; for η omit the (0,0)'s, leaving 2n + m − 3 points. In both cases the first coordinate sum of a candidate subfamily lies in [0, 2n − 2] and the second in [0, m + n − 2], so they are 0 or n and 0 or m respectively (as n ≤ m), and a short case analysis on the four fibre sizes rules out every case; in Lean the case analysis is a single call to `omega` after the fibre sizes and their bounds have been put in context. With an embedding of {1, …, L} into the index set for L below the bound, this gives `sConst_eq` and `etaConst_eq` — the s and η halves of Theorem 1.2 — and Gao's relation s = η + m − 1 for these groups.

*The Davenport constant* (`KemnitzDavenport.lean`) completes Theorem 1.2 with D(ℤₙ ⊕ ℤₘ) = n + m − 1 (`davConst_eq`). The proof is the usual one, with η(ℤₙ ⊕ ℤₙ) = 3n − 2 as the tool for extracting short zero-sum blocks. In the prime case (`dav_prime`), among 2p − 1 points of Fₚ² the two polynomials Σ a′ᵢxᵢ^{p−1} and Σ a″ᵢxᵢ^{p−1} have degree sum at most 2p − 2, so by the Chevalley–Warning theorem their number of common zeros is divisible by p; the zero vector is one of them, so there is another, and its support is a non-empty zero-sum subfamily. The square case (`int_dav_sq`) is by induction on the prime factorisation, and unlike the Kemnitz induction it needs blocks of variable length: for n = xy one extracts 2y − 2 disjoint non-empty blocks, each of length at most x and with both sums divisible by x, using η(ℤₓ ⊕ ℤₓ) ≤ 3x − 2, which leaves at least 2x − 1 points; one further block comes from those by D(ℤₓ ⊕ ℤₓ) ≤ 2x − 1; and the inductive hypothesis for y, applied to the 2y − 1 pairs of quotient sums, selects a non-empty set of blocks whose union is zero-sum modulo xy. The general case (`int_dav_rank_two`) extracts k − 1 disjoint non-empty blocks of length at most n: after j ≤ k − 2 of them at least n + nk − 1 − jn ≥ 3n − 1 ≥ 3n − 2 points remain, so η(ℤₙ ⊕ ℤₙ) = 3n − 2 applies; the remainder then has at least 2n − 1 points and gives one more block by the square case; the k block sums, divided by n, have a non-empty zero-sum subcollection by D(ℤₖ) = k — the case n = 1 of the bound for η — and the union of those blocks is the required subfamily. The lower bound (`dav_sharp`) is the points (1,0) taken n − 1 times and (0,1) taken m − 1 times, which have no non-empty zero-sum subfamily. With the values of η and s this gives η = D + n − 1 and s = D + n + m − 2 (`etaConst_eq_davConst_add`).

## 5. What was checked

The tree is pinned at Lean 4.25.0 and Mathlib v4.25.0 (`1ccd71f89c`). Everything below was run on the shipped sources, and the logs and scripts are in the deposit.

| check | result |
|---|---|
| build | `lake build`, 1 807 jobs, exit 0; the three modules in 57 s, 13 s, 20 s |
| forbidden tokens | no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` in the tree |
| axioms, 12 headline theorems | `propext`, `Classical.choice`, `Quot.sound`, nothing else |
| axioms, all 96 declarations | the same three axioms or a subset; no `sorryAx`, no `ofReduceBool` |
| statement mutations | 8 of 8 rejected (constant, conclusion and hypothesis tampering) |
| hypothesis ablation | 2 hypotheses shown necessary by a machine-checked counterexample; 1 further counterexample constructed but not formalised; 2 boundary cases recorded as not needed |
| non-vacuity | 8 concrete witnesses, each decided by the kernel |
| definition bridges | 8 bridges added and checked, including sConst n n = kemnitzNumber n |

The gate script (`gate.sh`) reproduces the first four rows and prints one `PASS` line; every timing and count in the table, with the command that produced it, is in the deposit's `NUMBERS.md`. The mutation suite changes one thing at a time, and each mutated statement is then attacked with the original proof term, which must fail to elaborate. The eight mutations are: the constant 4n − 3 of `kemnitzNumber_eq` to 4n − 2; the constant 2n + 2m − 3 of `sConst_eq` to 2n + 2m − 2; the constant 2n + m − 2 of `etaConst_eq` to 2n + m − 1; the constant n + m − 1 of `davConst_eq` to n + m; the conclusion `t.card = n` of `int_kemnitz` to `t.card = n + 1`; the conclusion `0 < ρ_p` of `reiher` to `2 ≤ ρ_p`; the strict inequality `3(p−1) < |s|` of `sgn_eq_zero` to a non-strict one; and the divisibility hypothesis of `sConst_eq` removed. All eight are rejected. This is a sensitivity test on the proof term, not a proof that the mutated statements are false; where falsity is known it is established separately, by the counterexamples below.

Two hypotheses carry content, and each is accompanied by a machine-checked counterexample: dropping n | m from `sConst_eq` makes the defining set empty at (n,m) = (2,3) — the constant family a ≡ 1 has Σ a = 3 on every 3-subset — so `sConst 2 3 = 0 ≠ 7`; dropping 1 ≤ m gives `sConst 2 0 = 0 ≠ 1`. A third counterexample exists but is only constructed, not formalised: relaxing the strict inequality of Proposition 2.1 to 3(p−1) ≤ |s| fails at p = 3 on six explicit points, whose signed count in the class 0 is 1. The hypotheses 3 ≤ p of Theorem 3.5 and 1 ≤ n of `kemnitzNumber_eq` are *not* needed at the boundary (p = 2 is the paper's `kemnitz_two`; at n = 0 both sides are 0), and the layer records those as empty cases rather than counting them as passes.

A machine-checked bridge closes a gap in the write-up: `kemnitzNumber n` and `sConst n n` are separate definitions in the tree, and Theorem 1.1 and Theorem 1.2 must agree on the diagonal. The bridge `kemnitzNumber n = sConst n n` is definitional, and with `sConst_eq` it gives `sConst n n = 4n − 3` — the two theorems are not only both true but visibly the same statement at n = m.

An independent exhaustive search over multisets, a short Python program in the archive, evaluates s and η for (n,m) ∈ {(1,1), (1,2), (1,3), (1,4), (2,2), (2,4), (3,3), (2,6)} and D for (n,m) ∈ {(1,1), (1,2), (1,5), (2,2), (2,4), (3,3), (2,6), (3,6), (4,4)}, and the values agree with Theorem 1.2. This check is not formalised: it is the paper's one computational (rather than kernel) result, and it is an independent confirmation, not part of the proof.

## 6. Prior art

The values of the Davenport constant of rank-two groups are already formalised, and we say so plainly.

**PaperLib** [20] (`google-deepmind/formal-papers`, the DeepMind formalisation library, at `e40841e`, imported 2026-12-04) proves, in `PaperLib/GroupTheory/FiniteAbelian/DavenportRankTwo.lean`, `AddCommGroup.davenportConstant_zmod_prod_zmod_of_dvd`: D(ℤ/n₁ × ℤ/n₂) = n₁ + n₂ − 1 for 0 < n₁ | n₂. It also proves the general binary formula gcd(a,b) + lcm(a,b) − 1, and D(G) = D*(G) for every finite abelian group of rank at most two. Our §4 is therefore an independent proof of a theorem that is already in a formal library, and we claim nothing for it.

| statement | status elsewhere at the pin searched |
|---|---|
| D(ℤₙ ⊕ ℤₘ) = n + m − 1 for n \| m, rank-two groups | **formalised** in PaperLib (`davenportConstant_zmod_prod_zmod_of_dvd`, `gcd + lcm − 1`, rank ≤ 2) |
| s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3, all n ≥ 1, m ≥ 1 with n \| m | not found; PaperLib has the cases C_m × C₂ (m even), (ℤ/2^a)^r, (ℤ/3)^r and cyclic |
| η(ℤₙ ⊕ ℤₘ) = 2n + m − 2, all n ≥ 1, m ≥ 1 with n \| m | not found; PaperLib has η(ℤ_p²) ≤ 3p − 2 and the cyclic values |
| Kemnitz's conjecture and Reiher's theorem | **not found** in any archive searched |
| signed Chevalley–Warning count S_c | not found; Mathlib has the solution-count form and PaperLib uses it once |
| Gao's relation s = η + exp − 1 | a *conjecture* in PaperLib (`GaoConjecture`); proved here only for rank two |

The searches, on 8 December 2026: Mathlib at the pin (no `kemnitz`, no zero-sum constant, EGZ present); PaperLib at `e40841e` (168 082 files, all zero-sum modules read); atlas-lean at `93a63289` (289 325 files; only weighted Davenport constants and the unrelated Davenport–Schinzel problem); Lean Pool [11] at `01db1d70` (Zakharov's asymptotic theorem [19] s(F_p^d) = p·w(F_p^d) + o(p), no exact constant); the Isabelle Archive of Formal Proofs [3, 4] (993 entries: `Chevalley_Warning`, `Erdos_Ginzburg_Ziv`, three Cauchy–Davenport entries, no Kemnitz, no Davenport constant); `formal-conjectures` (no Kemnitz statement); LeanAPAP (nothing). Rocq/Coq and HOL Light were not searched exhaustively; no development of these results is known to us there. A search cannot see a formalisation pushed after the date above, or one buried in a module whose name says nothing about zero sums. The queries, hit counts, dates and file locators behind each row of the table above are recorded in the deposit's `SCOUT.md`.

To our knowledge this is the first formal proof of Kemnitz's conjecture and of the general formulae for s and η of rank-two groups — a search finding, not a theorem; the Davenport constant of those groups had been formalised before, in PaperLib. We claim no priority over the mathematics.

## 7. Limits

The kernel checks the statements and proofs in the tree; it does not check the prose, the bibliography, the attribution of the theorems to Reiher, Alon–Dubiner, Olson and van Emde Boas, or the claim in §6 that a search found nothing. Those are the author's. The exhaustive search of §5 is not formalised. Nothing here covers rank three or higher, the inverse problems, or the higher-dimensional bounds; and the Lean statements use integer pairs with divisibility conditions rather than the abstract group ℤₙ ⊕ ℤₘ, which is equivalent by the lift of a sequence to integer representatives but is not the group-theoretic form a reader of [7] may expect.

## 8. Acknowledgements and use of AI

A large-language-model AI assistant was used to write the Lean proofs and the Python checking scripts, to run the prior-art searches, the numerical checks and the verification battery, and to draft this paper. The research idea, the choice of problem and the direction of the work were the author's, and the assistant worked under the author's direction throughout. The author takes responsibility for all content. Every formalised statement is checked by the Lean kernel; where a numbered result has no Lean formalisation, the paper says so in its verification section.

## References

* [1] N. Alon, M. Dubiner, *Zero-sum sets of prescribed size*, in: Combinatorics, Paul Erdős is Eighty, Vol. 1, Bolyai Soc. Math. Stud., Budapest, 1993, 33–50.
* [2] N. Alon, M. Dubiner, *A lattice point problem and additive number theory*, Combinatorica 15 (1995) 301–309.
* [3] A. F. Ramos, D. B. Hulak, R. J. G. B. de Queiroz, *The Chevalley–Warning theorem*, Archive of Formal Proofs (July 2026).
* [4] A. F. Ramos, D. B. Hulak, R. J. G. B. de Queiroz, *Erdős–Ginzburg–Ziv*, Archive of Formal Proofs (May 2026).
* [5] P. Erdős, A. Ginzburg, A. Ziv, *Theorem in the additive number theory*, Bull. Res. Council Israel 10F (1961) 41–43.
* [6] W. Gao, A. Geroldinger, *Zero-sum problems in finite abelian groups: a survey*, Expo. Math. 24 (2006) 337–369.
* [7] A. Geroldinger, F. Halter-Koch, *Non-Unique Factorizations: Algebraic, Combinatorial and Analytic Theory*, Chapman & Hall/CRC, 2006.
* [8] D. J. Grynkiewicz, *A generalization of the Chevalley–Warning and Ax–Katz theorems with a view towards combinatorial number theory*, arXiv:2208.12895 (2022).
* [9] H. Harborth, *Ein Extremalproblem für Gitterpunkte*, J. Reine Angew. Math. 262/263 (1973) 356–360.
* [10] A. Kemnitz, *On a lattice point problem*, Ars Combin. 16-B (1983) 151–160.
* [11] Lean Pool: an AI-maintained archive of formalized mathematics, arXiv:2609.25199 (2026); <https://github.com/Vilin97/lean-pool>.
* [12] L. de Moura, S. Ullrich, *The Lean 4 theorem prover and programming language*, in: CADE-28, LNCS 12699, Springer, 2021, 625–635.
* [13] J. E. Olson, *A combinatorial problem on finite Abelian groups, II*, J. Number Theory 1 (1969) 195–199.
* [14] C. Reiher, *On Kemnitz' conjecture concerning lattice-points in the plane*, Ramanujan J. 13 (2007) 333–337; arXiv:1603.06161.
* [15] L. Rónyai, *On a conjecture of Kemnitz*, Combinatorica 20 (2000) 569–573.
* [16] S. Savchev, F. Chen, *Kemnitz' conjecture revisited*, Discrete Math. 297 (2005) 196–201.
* [17] P. van Emde Boas, *A combinatorial problem on finite Abelian groups II*, Report ZW-1969-007, Mathematisch Centrum, Amsterdam, 1969.
* [18] The mathlib Community, *The Lean mathematical library*, in: CPP 2020, ACM, 2020, 367–381.
* [19] D. Zakharov, *Convex geometry and the Erdős–Ginzburg–Ziv problem*, arXiv:2002.09892 (2020).
* [20] Google DeepMind, *PaperLib: a library of formalised papers*, <https://github.com/google-deepmind/formal-papers>, commit `e40841e`.


--- STATEMENT SHEET ---

# Statement sheet — PaperKemnitz

Ground truth for the reviewers: the Lean signature of every statement the paper numbers, quoted
from `lake env lean Check.lean` on the tree at the pin (Lean 4.25.0, Mathlib v4.25.0 `1ccd71f89c`).
`#print axioms` on each of them reports exactly `propext, Classical.choice, Quot.sound`.

| paper | Lean name | signature |
|---|---|---|
| Thm 1.1 | `Kemnitz.int_kemnitz` | `∀ {ι : Type*} {n : ℕ} {s : Finset ι} (a b : ι → ℤ), 4 * n - 3 ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ↑n ∣ ∑ i ∈ t, a i ∧ ↑n ∣ ∑ i ∈ t, b i` |
| Thm 1.1 (sharp) | `Kemnitz.kemnitz_sharp` | `∀ {n : ℕ}, 1 ≤ n → ∀ (t : Finset (Fin 4 × Fin (n - 1))), t.card = n → ¬(↑n ∣ ∑ x ∈ t, cornerX x ∧ ↑n ∣ ∑ x ∈ t, cornerY x)` |
| Thm 1.1 (constant) | `Kemnitz.kemnitzNumber_eq` | `∀ {n : ℕ}, 1 ≤ n → kemnitzNumber n = 4 * n - 3` |
| Prop 2.1 | `Kemnitz.sgn_eq_zero` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p), 3 * (p - 1) < s.card → sgn a s c = 0` |
| Cor 3.1(a) | `Kemnitz.cor22` | `3 ≤ p → J.card = 3 * p - 3 → … ≡ 0` (five ρ terms) |
| Cor 3.1(b) | `Kemnitz.cor23`, `Kemnitz.cor24` | `3 * p - 2 ≤ J.card → J.card ≤ 3 * p - 1 → … ≡ 0`; `… → zs a J p = 0 → zs a J (2*p) ≡ -1` |
| Cor 3.2 | `Kemnitz.alon_dubiner` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) {J : Finset ι}, 3 ≤ p → J.card = 3 * p → ∑ i ∈ J, a i = 0 → 0 < zs a J p` |
| Cor 3.3(a) | `Kemnitz.cor26` | `3 ≤ p → X.card = 4 * p - 3 → (1 - v + z - t = 0) ∧ (u - w + s = 0)` |
| Cor 3.3(b) | `Kemnitz.cor27` | `3 ≤ p → X.card = 4 * p - 3 → 3 - 2u - 2v + w + z ≡ 0` |
| Lem 3.4 | `Kemnitz.lemma31` | `3 ≤ p → X.card = 4 * p - 3 → zs a X p = 0 → zs a X (p-1) ≡ zs a X (3*p-1)` |
| Thm 3.5 | `Kemnitz.reiher` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) {X : Finset ι}, 3 ≤ p → X.card = 4 * p - 3 → 0 < zs a X p` |
| §4 (p = 2) | `Kemnitz.kemnitz_two` | `X.card = 5 → ∃ t ⊆ X, t.card = 2 ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.zmod_prime` | `p prime → X.card = 4 * p - 3 → ∃ t ⊆ X, t.card = p ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.int_prime` | `p.Prime → s.card = 4 * p - 3 → ∃ t ⊆ s, t.card = p ∧ ↑p ∣ Σa ∧ ↑p ∣ Σb` |
| §4 | `Kemnitz.zmod_kemnitz` | `∀ a : ι → ZMod n × ZMod n, 4 * n - 3 ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.lattice` | `∀ (S : Finset (ℤ × ℤ)), 4 * n - 3 ≤ S.card → ∃ T ⊆ S, T.card = n ∧ ∃ c, ∑ x ∈ T, x = n • c` |
| §4 | `Kemnitz.int_eta` | `1 ≤ n → 3 * n - 2 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ n ∧ ↑n ∣ Σa ∧ ↑n ∣ Σb` |
| §4 | `Kemnitz.eta_sharp` | `1 ≤ n → t.Nonempty → t.card ≤ n → ¬(↑n ∣ Σ triX ∧ ↑n ∣ Σ triY)` |
| §4 | `Kemnitz.etaNumber_eq` | `∀ {n}, 1 ≤ n → etaNumber n = 3 * n - 2` |
| Thm 1.2 (s) | `Kemnitz.int_rank_two` | `1 ≤ n → 1 ≤ k → 2 * n + 2 * (n * k) - 3 ≤ s.card → ∃ t ⊆ s, t.card = n * k ∧ ↑n ∣ Σa ∧ ↑(n*k) ∣ Σb` |
| Thm 1.2 (s) | `Kemnitz.sConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → sConst n m = 2 * n + 2 * m - 3` |
| Thm 1.2 (η) | `Kemnitz.int_eta_rank_two` | `1 ≤ n → 1 ≤ m → n ∣ m → 2 * n + m - 2 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ m ∧ ↑n ∣ Σa ∧ ↑m ∣ Σb` |
| Thm 1.2 (η) | `Kemnitz.etaConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → etaConst n m = 2 * n + m - 2` |
| sharpness | `Kemnitz.rank_two_sharp`, `Kemnitz.eta_rank_two_sharp` | the extremal families of §4 |
| §4 (D) | `Kemnitz.dav_prime` | `s.card = 2 * p - 1 → ∃ t ⊆ s, t.Nonempty ∧ Σ_{i∈t} a i = 0` in `ZMod p × ZMod p` |
| §4 (D) | `Kemnitz.int_dav_sq` | `1 ≤ n → 2 * n - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ↑n ∣ Σa ∧ ↑n ∣ Σb` |
| §4 (D) | `Kemnitz.int_dav_rank_two` | `1 ≤ n → 1 ≤ k → n + n * k - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ↑n ∣ Σa ∧ ↑(n*k) ∣ Σb` |
| §4 (D) | `Kemnitz.dav_sharp` | `t.Nonempty → ¬(↑n ∣ Σ dvA ∧ ↑m ∣ Σ dvB)` |
| Thm 1.2 (D) | `Kemnitz.davConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → davConst n m = n + m - 1` |
| §4 (relations) | `Kemnitz.sConst_eq_etaConst_add` | `1 ≤ n → 1 ≤ m → n ∣ m → sConst n m = etaConst n m + m - 1` |
| §4 (relations) | `Kemnitz.etaConst_eq_davConst_add` | `… → etaConst n m = davConst n m + n - 1 ∧ sConst n m = davConst n m + n + m - 2` |
| §4 (relations) | `Kemnitz.kemnitzNumber_eq_etaNumber_add` | `1 ≤ n → kemnitzNumber n = etaNumber n + n - 1` |
| §5 (bridge, added) | `Kemnitz.kemnitzNumber_eq_sConst` | `kemnitzNumber n = sConst n n` (rfl) |

Ranges, not signatures: `cor22`/`cor23`/`cor24`/`cor26`/`cor27` abbreviate u, v, w, z, s, t, so
their exact statements are read from the tree at the anchors given in §3 of the paper.
