**Standing conventions I'm assuming.** A "sequence/family of length ℓ" is a function from an index set of cardinality ℓ (Fin ℓ or any finite type) into the target; a "subfamily" is a subset I of *indices* (so repeated values count separately); |I| is its cardinality; ρ_k(X) = #{I ⊆ X : |I| = k, Σ_{i∈I} a_i = 0} ∈ ℕ; "≡" in §3 means equality in F_p after casting naturals.

---

**Theorem 1.1 (Kemnitz/Reiher)**
- HYPOTHESES: n ∈ ℕ, n ≥ 1. a : ι → ℤ² with |ι| = 4n − 3 (write a_i = (x_i, y_i)).
- CONCLUSION: ∃ I ⊆ ι with |I| = n exactly, n ∣ Σ_{i∈I} x_i and n ∣ Σ_{i∈I} y_i, divisibility in ℤ. (Non-emptiness automatic since n ≥ 1.)
- OPTIMALITY: ∃ a family of length 4n − 4 in ℤ² (the four corners (0,0),(1,0),(0,1),(1,1) each n−1 times) with no such I; equivalently, for every L ≤ 4n−4 there is a length-L family with no such I, i.e. min{ℓ : every ℓ-family has such an I} = 4n − 3.
- QUANTIFIERS: sequence (indexed family, repetitions allowed); I is a subset of indices.

**Proposition 2.1 (signed Chevalley–Warning count)**
- HYPOTHESES: p prime; a : ι → F_p²; X a finite subset of ι with |X| > 3(p − 1) (i.e. |X| ≥ 3p − 2); c ∈ F_p.
- CONCLUSION: S_c(X) := Σ_{I ⊆ X, (|I| mod p) = c, Σ_{i∈I} a_i = 0} (−1)^{|I|} = 0 in F_p (the empty I is included when c = 0).
- QUANTIFIERS: a is a sequence; I ranges over all subsets of X (sets of indices). No oddness of p required by the statement.

**Corollary 3.2 (Alon–Dubiner)**
- HYPOTHESES: p prime (the section assumes p ≥ 3); a : ι → F_p²; J finite subset of ι with |J| = 3p exactly and Σ_{i∈J} a_i = 0 in F_p².
- CONCLUSION: ρ_p(J) > 0, i.e. ∃ I ⊆ J, |I| = p, Σ_{i∈I} a_i = 0 (I non-empty automatically).
- QUANTIFIERS: sequence; I a subset of indices of J. J need not sit inside a set of size 4p − 3.

**Lemma 3.4 (Reiher, Lemma 3.1)**
- HYPOTHESES: p ≥ 3 prime; a : ι → F_p²; X finite with |X| = 4p − 3; v = ρ_p(X) = 0 (as a natural number).
- CONCLUSION: u ≡ s (mod p), i.e. (ρ_{p−1}(X) : F_p) = (ρ_{3p−1}(X) : F_p); equivalently p ∣ ρ_{p−1}(X) − ρ_{3p−1}(X) in ℤ.
- QUANTIFIERS: sequence; counts over subsets of X.

**Theorem 3.5 (Reiher, prime case)**
- HYPOTHESES: p prime with p ≥ 3; a : ι → F_p²; X finite subset of ι with |X| = 4p − 3 exactly.
- CONCLUSION: ρ_p(X) > 0: ∃ I ⊆ X, |I| = p exactly, Σ_{i∈I} a_i = 0 in F_p².
- QUANTIFIERS: sequence; I a subset of indices. p = 2 excluded (done separately by pigeonhole).

**η(ℤ_n ⊕ ℤ_n) = 3n − 2 (§4)**
- HYPOTHESES: n ≥ 1.
- CONCLUSION: (upper) every family a : ι → ℤ² with |ι| = 3n − 2 has a **non-empty** I ⊆ ι with |I| ≤ n, n ∣ Σ_I x_i and n ∣ Σ_I y_i (in ℤ); (lower) the family (1,0),(0,1),(1,1) each taken n−1 times (length 3n − 3) has no non-empty I with |I| ≤ n and both sums divisible by n; hence min{ℓ : every ℓ-family has such an I} = 3n − 2 (etaNumber_eq), with shorter lengths handled by embedding into that family.
- QUANTIFIERS: sequence; I subset of indices.

**Theorem 1.2 (rank two), elements of ℤ_n ⊕ ℤ_m represented by integer pairs (a, b); "zero-sum" for I means n ∣ Σ_I a_i and m ∣ Σ_I b_i in ℤ.**
- HYPOTHESES (all three): n, m ∈ ℕ, 1 ≤ n, n ∣ m (prose: m = nk; k ≥ 1, i.e. m ≥ 1, needed and presumably assumed).
- (i) D(ℤ_n ⊕ ℤ_m) = n + m − 1: min{ℓ : every family of ℓ integer pairs has a **non-empty** zero-sum subfamily} = n + m − 1; extremal family (1,0)×(n−1), (0,1)×(m−1).
- (ii) η(ℤ_n ⊕ ℤ_m) = 2n + m − 2: min{ℓ : every ℓ-family has a **non-empty** zero-sum I with |I| ≤ m} = 2n + m − 2 (exp = m); extremal family (0,1)×(m−1), (1,0)×(n−1), (1,1)×(n−1).
- (iii) s(ℤ_n ⊕ ℤ_m) = 2n + 2m − 3: min{ℓ : every ℓ-family has a zero-sum I with |I| = m exactly} = 2n + 2m − 3; extremal family (0,0)×(m−1), (0,1)×(m−1), (1,0)×(n−1), (1,1)×(n−1).
- QUANTIFIERS: sequences of integer pairs (repetitions allowed); I a subset of indices; "min" is the least ℓ, with monotonicity in ℓ (restriction) making "every ℓ-family" and "every family of length ≥ ℓ" agree.

---

**Ambiguities (two readers could formalise differently):**
- Index set: Fin ℓ vs arbitrary Fintype of cardinality ℓ vs Finset X inside a larger ι.
- Sequence vs set vs multiset: Reiher's "set of lattice points with integral centroid" (lattice form) vs the headline indexed-family form.
- Optimality clause of 1.1: one bad family of length 4n−4, vs bad families for all L < 4n−3, vs equality of an sInf-defined constant (with ℕ's sInf ∅ = 0 convention).
- Whether constants are "least ℓ such that every ℓ-family …" or "… every family of length ≥ ℓ …".
- n ≥ 1 vs n > 0 vs n ≥ 2 in 1.1 and §4; behaviour of 4n−3, 3n−2 under truncated ℕ subtraction at n = 0.
- Theorem 1.2: whether m = 0 is admitted by "n ∣ m" (then m ∣ Σb means Σb = 0 and the statements fail); "m = nk" with k ≥ 1 vs k ≥ 0 unstated.
- Divisibility in ℤ of lifted pairs vs equality in the group ℤ_n ⊕ ℤ_m (or (ℤ/n)² for Theorem 1.1); whether the integer-pair constant is proved equal to the group constant or just asserted equivalent.
- exp(G) in η and s: m vs lcm(n,m) vs explicit expression.
- Prop 2.1: p odd or arbitrary prime; c ∈ F_p vs a natural residue; whether the empty subset is counted; sign (−1)^{|I|} taken in F_p or ℤ; |X| > 3(p−1) strict vs ≥ 3p−2.
- Cor 3.2: p ≥ 3 (section standing assumption) vs any prime; whether J must be a subset of an X with |X| = 4p−3 (standing "|X| = 4p−3").
- Lemma 3.4 / Cor 3.3: congruence as equality of casts in F_p, Nat.ModEq, or Int divisibility; v = 0 as ℕ vs as F_p (the latter weaker).
- Theorem 3.5: "|X| = 4p−3" exactly vs ≥ 4p−3; p ≥ 3 vs p odd vs any prime (p = 2 handled separately).
- η statements: whether "non-empty" is explicit in the conclusion or encoded as 1 ≤ |I| ≤ n; whether the extremal family for η is presented as one family of length 3n−3 / 2n+m−3 or via embeddings for all shorter lengths.
- D case: whether D(ℤ_k) = k used for the quotient is the n = 1 instance of η or of D.
- "coordinate sums both divisible by n" vs "centroid is a lattice point": identical only when I has exactly n elements, which the statement fixes.