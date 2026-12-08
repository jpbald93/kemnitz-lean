# Layer 15 — the claims the paper makes about what is formalised elsewhere

Every sentence of `PAPER.md` that says something is (or is not) formalised somewhere else, with a
locator at the pinned commit of that library, and a level:

- **L1 exact** — the same statement, same hypotheses;
- **L2 special case** — an instance of ours (smaller group, smaller dimension, fixed prime);
- **L3 weaker** — a bound where we have an equality, or a variant;
- **L4 statement only** — the notion or conjecture is recorded, but nothing is proved.

| paper sentence (§) | claim | locator | level | verdict |
|---|---|---|---|---|
| §1 "Mathlib contains the Erdős–Ginzburg–Ziv theorem, proved by Dillies from the Chevalley–Warning theorem" | EGZ for `2n−1` integers | `Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean:106` `Int.erdos_ginzburg_ziv`; `:180` `ZMod.erdos_ginzburg_ziv` | L1 (for EGZ itself, which is not our theorem) | accurate |
| §1 "we use it in §4" | the rank-two upper bound uses Mathlib's EGZ | same file, imported by `Segre/KemnitzRankTwo.lean:2` | L1 | accurate |
| §1 "Mathlib's Chevalley–Warning theorem" | `char_dvd_card_solutions_of_fintype_sum_lt` | `Mathlib/FieldTheory/ChevalleyWarning.lean` | L1 | accurate; this is the engine of Prop 2.1 |
| §1 "Mathlib's Lucas congruence" | `Choose.choose_modEq_choose_mod_mul_choose_div_nat` | `Mathlib/Data/Nat/Choose/Lucas.lean` | L1 | accurate |
| §6 "Lean Pool … Zakharov's formalisation of his asymptotic determination of s(F_p^d)" | `s(F_p^d) = p·w(F_p^d) + o(p)` | `Vilin97/lean-pool` @ `01db1d70`, `LeanPool/ErdosGinzburgZiv/EGZ/MainTheorem.lean:29` `theorem_1_2` | L3 | accurate: an asymptotic theorem, it does not give the exact value and does not imply Kemnitz |
| §6 "the Isabelle Archive of Formal Proofs has the Chevalley–Warning theorem [3]" | CW in Isabelle | AFP entry `Chevalley_Warning` (13 July 2026) | L1 | accurate |
| §6 "[4] Erdos–Ginzburg–Ziv, AFP" (added at the revision) | EGZ in Isabelle | AFP entry `Erdos_Ginzburg_Ziv` (9 May 2026) | L1 | accurate; absent from the author's draft, added |
| §6 "PaperLib … proves D(ℤ/n₁ × ℤ/n₂) = n₁ + n₂ − 1" | D for rank two | PaperLib @ `e40841e`, `PaperLib/GroupTheory/FiniteAbelian/DavenportRankTwo.lean:341` `davenportConstant_zmod_prod_zmod_of_dvd`; `:353` gcd+lcm form; `:384`/`:422` all rank ≤ 2 | L1 | accurate; this is the claim that kills the draft's first-ness sentence for D |
| §6 "PaperLib has the cases C_m × C₂ (m even), (ℤ/2^a)^r, (ℤ/3)^r and cyclic" for s | special cases of s | `Combinatorics/Additive/BicyclicZeroSum.lean:259`; `Combinatorics/Additive/ZeroSumConstants/Harborth.lean:720` `egzConstant_pi_zmod_two_pow`, `:854` `egzConstant_pi_zmod_three`; `Combinatorics/Additive/ZeroSum/Constant.lean` `egzConstant_zmod` | L2 | accurate |
| §6 "PaperLib has η(ℤ_p²) ≤ 3p − 2 and the cyclic values" | bound, not equality | `DavenportRankTwo.lean:60` `exists_nonempty_zero_sum_card_le_prime_zmod_prod`; `ZeroSum/Constant.lean` `etaConstant_zmod` | L3 | accurate |
| §6 "Gao's relation is a conjecture in PaperLib" | `GaoConjecture` is a definition, nothing proved | `Combinatorics/Additive/ZeroSum/Constant.lean:286` | L4 | accurate |
| §6 "no formalisation of Kemnitz found in Mathlib, PaperLib, atlas, Lean Pool, AFP, formal-conjectures, LeanAPAP" | absence | `SCOUT.md` §Sources searched, with hit counts | — | a search record, not a theorem; §7 says so |
| §7 "the Lean statements use integer pairs with divisibility conditions rather than the abstract group" | design note | `Segre/KemnitzRankTwo.lean:27`, `:220` | — | accurate |

## The two sentences that had to change

1. **The abstract's first-ness claim for D** ("the first of D for the groups of rank two that are
   not p-groups") is **false** at `PaperLib@e40841e` and is removed. The replacement sentence names
   PaperLib and keeps the priority claim only for Kemnitz/Reiher and for the exact s and η.
2. **The draft's prior-art paragraph** named Mathlib, Lean Pool, `formal-conjectures`, the file
   names of `open-math-agents`, the AFP and "the web", but not PaperLib and not the AFP's EGZ
   entry. Both are now named with locators, and the searches that found them are in `SCOUT.md`.

## What is *not* verified here

- `[PRT26]` (Pop–Rad–Ţurcaş, arXiv:2611.20197), cited by the draft for Olson's theorem for
  p-groups and rank-three Davenport constants: the preprint was not retrieved in this run, and the
  claim about what it formalises rests on the draft. PaperLib's `Olson.lean` proves Olson's theorem
  independently, so the *mathematical* statement is not in doubt; only the attribution of the
  formalisation is unchecked. Flagged in `VERIFICATION.md`.
- The AFP entry contents were read at the abstract level, not line by line.
