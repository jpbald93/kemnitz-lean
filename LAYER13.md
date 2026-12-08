# Layer 13 — blind re-statement of the prose

Method. The prose of `PAPER.md` was stripped of every Lean block, every backticked identifier and
every section that names a Lean notion (§5, §6, §8, references), and given to `claude-fable-5-1` —
a model that wrote neither the Lean nor this paper's code — with one instruction: write down, for
Theorem 1.1 (with its optimality clause), Proposition 2.1, Corollary 3.2, Lemma 3.4, Theorem 3.5,
the η(ℤₙ⊕ℤₙ) = 3n−2 statement, and the three identities of Theorem 1.2, the hypotheses, the
conclusion, the quantifiers, and every place where two readers could differ. The prompt is
`blind/prompt.md`, the input `blind/prose_for_blind.md`, the answer `blind/raw_blind.md`.

Result: **5 of 5 groups SAME** up to the translation the writer states (indexed families, subsets
of indices, divisibility in ℤ, congruences as equalities of casts in 𝔽ₚ). The comparison that
matters is the ambiguity list, because a statement a blind reader gets *wrong* is a statement the
paper does not determine.

| blind reading | tree | verdict |
|---|---|---|
| Thm 1.1: `n ≥ 1`, family length `4n−3`, `∃ I`, `|I| = n`, `n ∣` both sums, plus a bad family of length `4n−4` | `int_kemnitz` (`4n−3 ≤ #s`, `#t = n`), `kemnitz_sharp`, `kemnitzNumber_eq` | SAME |
| Prop 2.1: `|X| > 3(p−1)`, `c ∈ 𝔽ₚ`, signed sum over subsets with `|I| ≡ c`, empty `I` counted at `c = 0` | `sgn_eq_zero` | SAME |
| Cor 3.2: `|J| = 3p`, `Σ_J a = 0`, `ρ_p(J) > 0` | `alon_dubiner` | SAME |
| Lem 3.4: `v = 0` (as a natural), `ρ_{p−1} ≡ ρ_{3p−1}` in 𝔽ₚ | `lemma31` | SAME |
| Thm 3.5: `p ≥ 3`, `|X| = 4p−3`, `ρ_p(X) > 0` | `reiher` | SAME |
| η: non-empty `I`, `|I| ≤ n`, extremal family of `3n−3` points | `int_eta`, `eta_sharp`, `etaNumber_eq` | SAME |
| Thm 1.2: `1 ≤ n`, `n ∣ m`, `k ≥ 1`; `D` non-empty, `η` non-empty `|I| ≤ m`, `s` exactly `m` | `davConst_eq`, `etaConst_eq`, `sConst_eq` | SAME |

Two ambiguities the blind reader raised are real defects of the draft, and both were found
independently by the reviewers (Astra B1 and blind A6): **whether `1 ≤ n ∣ m` admits `m = 0`**,
and **whether the constants are "every ℓ-family" or "every family of length ≥ ℓ"**. The first
is fixed in the text of Theorem 1.2 at this revision ("1 ≤ n and 1 ≤ m with n ∣ m"); the second
is settled by the tree — `sConst`, `etaConst`, `davConst` are infima over exact lengths, and
monotonicity (a subfamily of a longer family) makes the two readings agree, which is exactly what
`Nat.sInf_le` uses in the proofs.

The remaining ambiguities the blind reader lists (index set `Fin ℓ` vs a Finset of a larger type,
congruence as `Nat.ModEq` vs equality of casts, `exp(G)` written as `m` vs `lcm`) are choices the
paper need not fix because every choice gives the same proposition; the tree fixes them once, and
`LAYER14.md` records which sentence is tied to which declaration.

The comparison itself is by reading, not by a Lean proof of equivalence: a blind restatement in
prose cannot be turned into a Lean statement mechanically. What is machine-checked is the direction
the paper relies on — `STATEMENT_SHEET.md` quotes the signatures and `Check.lean` prints them from
the kernel.
