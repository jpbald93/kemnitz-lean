# SCOUT — PaperKemnitz: evidence log for the prior-art gate

Paper: *Kemnitz's conjecture in Lean: Reiher's theorem and the zero-sum constants D, η and s of the
finite abelian groups of rank at most two* — author's draft v2, 5 December 2026, 9 pp (amsart,
`kemnitz-lean-paper-v2.pdf`, sha256 `4f6a84262f48acfb525f757ad4ca08d6b9d91bbd0b4233ab4566ae354c46522a`).
Gate: `GATE.md`.
Run 2026-12-08, 17:40–18:05Z. **Post-hoc**: the Lean development shipped with the draft, so the
gate cannot precede the author's formalisation; what it decides is what the *paper* may claim.

## The decisive find

`google-deepmind/formal-papers` (PaperLib) at `e40841e338ca701766205118b02a9f4339ceef94`
(2026-12-07) already proves the paper's **Davenport-constant theorem** for every group of rank at
most two, in a strictly more general form than the paper states it:

| paper claim | PaperLib@`e40841e` module | declaration |
|---|---|---|
| `davConst_eq`: `D(ℤ_n ⊕ ℤ_m) = n + m − 1` for `1 ≤ n ∣ m` | `PaperLib/GroupTheory/FiniteAbelian/DavenportRankTwo.lean` (l. 341) | `AddCommGroup.davenportConstant_zmod_prod_zmod_of_dvd` |
| same, without a divisibility hypothesis | same file (l. 353) | `AddCommGroup.davenportConstant_zmod_prod_zmod` : `D(ℤ_a ⊕ ℤ_b) = gcd(a,b) + lcm(a,b) − 1` |
| `D(G) = D*(G)` for every group of rank ≤ 2 | same file (l. 384, 422) | `davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two` (additive and multiplicative) |
| `dav_prime`, `int_dav_sq` | `DavenportRankTwo.lean`, `Davenport.lean`, `Olson.lean`, `VanEmdeBoas.lean` | `davenportConstant_zmod_prod_zmod_le_of_dvd`, Olson's theorem, van Emde Boas–Kruyswijk |
| `etaConst_eq_davConst_add` (half: `η = D + n − 1`) | `ZeroSumConstants/Basic.lean`, `ZeroSum/Constant.lean` | `HasPropertyC.etaConstant_sub_one_eq`, `AddCommGroup.etaConstant_add_exponent_sub_one_le_egzConstant` |

`davenportConstant_zmod_prod_zmod_of_dvd` is the same theorem as `davConst_eq`, on the abstract
group `ZMod n₁ × ZMod n₂` rather than on integer pairs with divisibility conditions; the
integer-pair encoding of `davConst` is definitionally the same object. All of these landed in one
import commit `73c76b4b` dated **2026-12-04**, i.e. before the draft's own search date of
5 December 2026.

## What PaperLib does *not* have

Checked by module inventory (168 082 files at `e40841e`), by file name and by reading the
zero-sum modules listed below.

- **No Kemnitz / Reiher theorem.** No module, declaration or comment mentions Kemnitz or Reiher's
  theorem; no statement of the shape `s(ℤ_n²) = 4n − 3` exists. `Combinatorics/Additive/ZeroSum/Count.lean`
  defines `PaperLib.Finset.zeroSumCount` ("corresponding to Reiher's ρ_k(X)") and the double-counting
  identities, but the count is a definition, not the vanishing theorem.
- **No `s(ℤ_n ⊕ ℤ_m) = 2n + 2m − 3` for general `n ∣ m`.** Exact `s` is proved only for: cyclic
  groups (`etaConstant_zmod`, `egzConstant_zmod`, `IsAddCyclic.egzConstant_eq_two_mul_card_sub_one`);
  groups of exponent 2 ; `(ℤ/2^a)^r` and `(ℤ/3)^r` (`ZeroSumConstants/Harborth.lean` l. 720, 854);
  `C_m × C_2` with `m` even (`Combinatorics/Additive/BicyclicZeroSum.lean`, `s(C_m × C_2) = 2m + 1`).
  The rank-two general case is only bounded: `two_mul_davenport_sub_one_add_two_mul_exp_sub_one_le_egz_prod_zmod`.
- **No `η(ℤ_n ⊕ ℤ_m) = 2n + m − 2` for general `n ∣ m`.** What exists is the upper bound
  `η(ℤ_p × ℤ_p) ≤ 3p − 2` (`DavenportRankTwo.lean` l. 60,
  `exists_nonempty_zero_sum_card_le_prime_zmod_prod`) and the cyclic values.
- **No signed Chevalley–Warning statement** `S_c(X) = 0`; Mathlib has
  `char_dvd_card_solutions_of_fintype_sum_lt` and PaperLib uses it once
  (`PGroupApproximation.lean:430`).
- **Gao's relation is a conjecture there**, `AddCommGroup.GaoConjecture`, not a theorem.

## Sources searched

1. **Mathlib at the pin** — `leanprover-community/mathlib4` v4.25.0 = `1ccd71f89c`, the copy at
   `~/singer_lean/.lake/packages/mathlib` used by every build here.
   - `grep -ril kemnitz Mathlib` → **0 files**.
   - `grep -ril davenport Mathlib` → 2 files, both Cauchy–Davenport
     (`Combinatorics/Additive/CauchyDavenport.lean`, `…/ETransform.lean`); the Davenport **constant**
     `D(G)` is absent.
   - `grep -rl erdos_ginzburg_ziv Mathlib` → 1 file, `Combinatorics/Additive/ErdosGinzburgZiv.lean`
     (`Int.erdos_ginzburg_ziv` l. 106, `ZMod.erdos_ginzburg_ziv` l. 180) — used by the paper.
   - `grep -rn "zeroSum\|IsZeroSum" Mathlib/Combinatorics` → **0 hits**: no zero-sum constants.
   - Chevalley–Warning `char_dvd_card_solutions_of_fintype_sum_lt` present (used by the paper);
     Lucas' theorem `Choose.choose_modEq_choose_mod_mul_choose_div_nat` present (used).
2. **PaperLib** — `google-deepmind/formal-papers` @ `e40841e` (2026-12-07), blobless clone,
   168 082 tracked files. File-name sweep for `kemnitz|davenport|zerosum|zero_sum|egz|ginzburg|reiher`
   → 40 Lean modules + annotations; all of `PaperLib/Combinatorics/Additive/ZeroSum*`,
   `PaperLib/GroupTheory/FiniteAbelian/{Davenport,DavenportRankTwo,Olson,VanEmdeBoas,ZeroSumInvariants}.lean`,
   `PaperLib/Combinatorics/Additive/{BicyclicZeroSum,AlgebraicZeroSum,QuadraticDavenport}.lean`
   and `ZeroSumConstants/*` read. Content grep for `Kemnitz|Reiher|4 * n - 3` across the checked-out
   zero-sum tree → the only hits are `Reiher's ρ_k` in `ZeroSum/Count.lean:15` and Reiher's *Kneser*
   lemma in `MaximalSumFree.lean` (an unrelated theorem of the same author).
3. **atlas-lean** — `facebookresearch/atlas-lean` @ `93a63289` (2026-12-08), 289 325 files, file list
   swept for `kemnitz|reiher|davenport|zerosum|zero_sum|ginzburg|egz`; `MathlibExt/Combinatorics/Additive`
   (228 files) checked out and grepped. One `Davenport` hit is the **Davenport–Schinzel** problem
   (`CSLibExt/Algorithms/Lean/Geometry/DavenportSchinzel.lean`); the rest are *weighted* Davenport
   constants (`WeightedDavenportInterval.lean`, `SquareWeightedZeroSum*`, Paul–Paul 2024).
   No Kemnitz, no EGZ constant of a group, no rank-two constant.
4. **Lean Pool** — `Vilin97/lean-pool` @ `01db1d70` (2026-10-07), 23 105 files. `LeanPool/ErdosGinzburgZiv`
   (185 files, D. Zakharov) is the asymptotic theorem: `EGZ.theorem_1_2 : MainAsymptotic d` —
   `s(𝔽_p^d) = p·w(𝔽_p^d) + o(p)` as `p → ∞`, for fixed `d`. No Kemnitz case, no exact constant.
5. **Isabelle AFP** — entry list `https://www.isa-afp.org/` (993 entries, fetched 2026-12-08).
   Matching entries: `Chevalley_Warning` (13 July 2026), `Erdos_Ginzburg_Ziv` (9 May 2026,
   Ramos–Hulak–de Queiroz: EGZ for integer multisets), `Cauchy_Davenport_Vosper`,
   `Generalized_Cauchy_Davenport`, `Kneser_Cauchy_Davenport`. **No entry for Kemnitz, Reiher,
   Davenport constants, η or s.** The paper's [AFPcw] is real; it does not mention `Erdos_Ginzburg_Ziv`,
   which exists and should be cited next to it.
6. **Rocq/Coq** — no archive-wide machine search (no local corpus); web search for a formalisation of
   the Davenport constant in Coq returns nothing; recorded as a gap, as in the earlier papers of this
   series.
7. **HOL Light** — no archive-wide search; the Multivariate library has no zero-sum development;
   recorded as a gap.
8. **`google-deepmind/formal-conjectures`** @ `b9c9557d` (2026-12-08): file-name sweep for
   `kemnitz|davenport|zerosum|zero_sum|ginzburg|egz` → 0 files. Kemnitz's conjecture is not even
   recorded there as a formal-conjecture statement.
9. **LeanAPAP** (`YaelDillies/LeanAPAP` @ `7ef26d9`, 2026-12-04): 0 files matching the same sweep.
10. **Literature.** The named results are as cited: Kemnitz 1983, Reiher (Ramanujan J. 13 (2007)
    333–337, arXiv:1603.06161), Alon–Dubiner 1993, Olson 1969, van Emde Boas 1969, Gao–Geroldinger
    2006, Geroldinger–Halter-Koch 2006 Thm 5.8.3. The draft's own prior-art paragraph names Mathlib,
    Lean Pool, `formal-conjectures`, the file names of `open-math-agents`, the AFP and "the web".

## Gaps

- GitHub *code search* was not used (it needs an authenticated token here); the four Lean archives
  were cloned and searched by file name, and the zero-sum subtrees read. A declaration buried in an
  unrelated module of PaperLib/atlas/Pool could in principle be missed; the reverse risk is covered
  by reading every module whose *name* is about zero-sum constants.
- Rocq/Coq and HOL Light archives were not machine-searched.
- `open-math-agents` was not cloned (the draft searched its file names only); same limitation.
- A formalisation pushed after 2026-12-08 would not be in this sweep.

## Consequence

**REFRAME** (see `GATE.md`): no first-ness claim for `D` for rank-two groups; PaperLib cited at
`e40841e` as the earlier formalisation of the whole of Theorem 5.8.3's `D` half, in a more general
form; the paper's contribution restated as the first formal proof of Kemnitz's conjecture / Reiher's
theorem and of the exact `s` and `η` of rank-two groups (with the `D` values reproduced
independently as the last piece of the same development).
