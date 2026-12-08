# Layer 14 — every declaration against the sentence citing it

Method: each numbered statement of `PAPER.md` is put beside the signature of the declaration that
carries it (from `lake env lean Check.lean`, quoted in `STATEMENT_SHEET.md`), and classified:

- **SAME** — the prose and the Lean say the same thing, hypothesis for hypothesis;
- **narrower** — the Lean proves a special case of what the prose says;
- **stronger** — the Lean proves more than the prose claims;
- **different** — the two say different things (a defect);
- **orphan** — a declaration the paper never cites, or a sentence with no declaration.

| paper | declaration | verdict | note |
|---|---|---|---|
| Thm 1.1 first sentence, "any 4n−3 lattice points … there are n" | `Kemnitz.int_kemnitz` | SAME | Lean: `4 * n - 3 ≤ s.card`, `t.card = n`, `↑n ∣ Σa`, `↑n ∣ Σb`, families `ι → ℤ`; "any 4n−3" is the case of equality, and the `≤` form is the same statement for a longer family |
| Thm 1.1 "cannot be lowered" | `Kemnitz.kemnitz_sharp` + `Kemnitz.kemnitzNumber_eq` | SAME | sharpness is a statement about the extremal family of 4n−4 points, and `kemnitzNumber_eq` is the least-length form; the two together are exactly "4n−3 is least" |
| Prop 2.1 | `Kemnitz.sgn_eq_zero` | SAME | `3 * (p - 1) < s.card` is `|X| > 3(p−1)`; the conclusion `sgn a s c = 0` is in `ZMod p` |
| Cor 3.1(a) | `Kemnitz.cor22` | SAME | `3 ≤ p`, `#J = 3*p-3` |
| Cor 3.1(b) | `Kemnitz.cor23`, `Kemnitz.cor24` | SAME | `3*p-2 ≤ #J ≤ 3*p-1`, and the conditional `ρ_p = 0 → ρ_{2p} ≡ −1` |
| Cor 3.2 | `Kemnitz.alon_dubiner` | SAME | `3 ≤ p`, `#J = 3*p`, `Σ_J a = 0`, conclusion `0 < zs a J p` |
| Cor 3.3(a) | `Kemnitz.cor26` | SAME | both congruences as one conjunction |
| Cor 3.3(b) | `Kemnitz.cor27` | SAME | |
| Lemma 3.4 | `Kemnitz.lemma31` | SAME | hypothesis is `zs a X p = 0`, i.e. `v = 0` |
| Thm 3.5 | `Kemnitz.reiher` | SAME | `3 ≤ p`, `#X = 4*p-3`, `0 < zs a X p` |
| §4, p = 2 | `Kemnitz.kemnitz_two` | SAME | five points give two with zero sum |
| §4, prime modulus | `Kemnitz.zmod_prime`, `Kemnitz.int_prime` | SAME | |
| §4, all moduli | `Kemnitz.int_kemnitz` | SAME | cited again, correctly |
| §4, `(ℤ/n)²` form | `Kemnitz.zmod_kemnitz` | SAME | |
| §4, lattice/centroid form | `Kemnitz.lattice` | SAME | `∃ c, Σ_{x∈T} x = n • c` is "the centroid is a lattice point" |
| §4, η(ℤₙ ⊕ ℤₙ) upper bound | `Kemnitz.int_eta` | SAME | `t.Nonempty`, `t.card ≤ n` — the paper says "non-empty subfamily of at most n" |
| §4, η sharpness | `Kemnitz.eta_sharp` | SAME | |
| §4, η(ℤₙ ⊕ ℤₙ) = 3n − 2 | `Kemnitz.etaNumber_eq` | SAME | |
| Thm 1.2, s upper bound | `Kemnitz.int_rank_two` | SAME | `2*n + 2*(n*k) - 3 ≤ #s`, conclusion `#t = n*k` — note the Lean proves it with `m = n*k`, the paper with `m` and `n ∣ m`; same by `obtain ⟨k, rfl⟩` |
| Thm 1.2, s value | `Kemnitz.sConst_eq` | SAME | |
| Thm 1.2, η upper bound | `Kemnitz.int_eta_rank_two` | SAME | |
| Thm 1.2, η value | `Kemnitz.etaConst_eq` | SAME | |
| Thm 1.2, lower bounds | `Kemnitz.rank_two_sharp`, `Kemnitz.eta_rank_two_sharp` | SAME | the extremal families are the ones §4 describes |
| Thm 1.2, D prime case | `Kemnitz.dav_prime` | SAME | |
| Thm 1.2, D square case | `Kemnitz.int_dav_sq` | SAME | |
| Thm 1.2, D general case | `Kemnitz.int_dav_rank_two` | SAME | |
| Thm 1.2, D lower bound | `Kemnitz.dav_sharp` | SAME | |
| Thm 1.2, D value | `Kemnitz.davConst_eq` | SAME | **but** the same theorem is in PaperLib (§6), which the paper now says |
| §4, Gao's relation (s = η + m − 1) | `Kemnitz.sConst_eq_etaConst_add` | SAME | |
| §4, relations s = D + n + m − 2, η = D + n − 1 | `Kemnitz.etaConst_eq_davConst_add` | SAME | |
| §4, Gao for ℤₙ ⊕ ℤₙ | `Kemnitz.kemnitzNumber_eq_etaNumber_add` | SAME | the paper says "Gao's relation s = η + exp − 1 for rank two"; for the diagonal this is the same statement |
| §5, bridge to Theorem 1.2 | `Kemnitz.kemnitzNumber_eq_sConst` | SAME | added by the pipeline, flagged as such |
| §5, exhaustive search | `check/brute_force_constants.py`, `check/brute_force_davenport.py` | **orphan (not Lean)** | no declaration; the paper says so in §5 |

## Narrower / stronger — the two places worth stating

1. **Theorem 1.2's `s` upper bound is proved with `m = n·k`.** `int_rank_two` takes `k` and works
   with `n*k`; `sConst_eq` converts the divisibility hypothesis into `⟨k, rfl⟩`. That is a
   strengthening of the hypothesis, not of the conclusion; the classification is SAME.
2. **`int_kemnitz` is stated with `4n−3 ≤ #s`, not `= `.** The paper's "Among any 4n−3" is the
   equality case, and the Lean form is the monotone version. SAME, but a reader who checks only the
   printed sentence sees a strictly weaker statement in the paper than in the tree.

## Orphans on the Lean side

Five declarations are not cited by any sentence, and none is needed by a numbered statement:
`int_dav_prime` (an integer form of `dav_prime`), `davConst_sq` (the diagonal of `davConst_eq`),
`sConst_one`, `etaConst_one` (the n = 1 case, which the paper mentions in words but does not
anchor), and `kemnitzNumber_eq_etaNumber_add` (cited in §4 but without an anchor). The paper's §4
sentence "The case n = 1 of Theorem 1.2 gives back s(ℤₘ) = 2m − 1 and η(ℤₘ) = m" is exactly
`sConst_one` and `etaConst_one`; the anchor was added at the revision.

## Statements with no declaration, and declarations with no statement

- Prose-only: the historical attributions in §1 and §6, the claim that the development uses only
  the standard axioms (§5 — backed by `Axioms.lean`, not by a theorem), the exhaustive-search
  paragraph (§5), and the search record of §6. All of these are marked as prose in
  `VERIFICATION.md`.
- Numbered statements without a declaration: none. Every numbered statement of the paper — Thm 1.1,
  Prop 2.1, Cor 3.1, Cor 3.2, Cor 3.3, Lem 3.4, Thm 3.5, Thm 1.2 — is tied to a declaration.
