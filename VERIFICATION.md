# VERIFICATION — PaperKemnitz

What the Lean tree proves, what the battery checked, and what rests on prose. Everything below was
run in this workspace on 2026-12-08; the logs are in `verification/`.

## Pin

Lean 4.25.0 (`leanprover/lean4:v4.25.0`), Mathlib v4.25.0
(`leanprover-community/mathlib4` @ `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33`), the author's
archive `kemnitz-lean-v2.zip` sha256 `4ca17999cc2e921b8b389b04bd911e79d524843c54a15b40f532f9b80fe5cd35`,
whose own `SHA256SUMS` verifies 12/12. File hashes: `PIN.md`.

## The fifteen layers

| layer | what it is | result | record |
|---|---|---|---|
| 1 gate | forbidden tokens, build, `#check` of 24 headlines, axioms | **PASS** (25 `#check` lines, standard axioms) | `checks/gate.sh`, `verification/gate_last.log` |
| 2 tamper | 8 statements perturbed (constant, conclusion, hypothesis) — Lean must reject | **8/8 rejected** | `checks/mutants/M1–M8.lean` |
| 3 axiom audit | `#print axioms` on **all 96** declarations, not only the headlines | **96/96 standard** (`propext`, `Classical.choice`, `Quot.sound`, or a subset) | `verification/axioms_all.log` |
| 4 conclusion mutations | included in layer 2: `4n−3→4n−2`, `2n+2m−3→2n+2m−2`, `2n+m−2→2n+m−1`, `n+m−1→n+m`, `t.card=n→n+1`, `ρ_p>0→2≤ρ_p` | **6/6 rejected** | `checks/mutants/` |
| 5 contradiction probe | 15 boundary values, the three relations and the diagonal at the same values | **compiles; no inconsistency** | `checks/Contradiction.lean` |
| 6 hypothesis ablation | drop `n ∣ m`, drop `1 ≤ m`, drop strictness of `3(p−1) < |s|`, drop `3 ≤ p`, drop `1 ≤ n` | **2 machine-checked counterexamples, 1 unformalised counterexample by construction, 2 empty** | `checks/Ablate.lean` |
| 7 unused-variable linter | `lean -Dlinter.unusedVariables=true` on each module | **0 warnings** | `verification/lint.log` |
| 8 satisfiability | concrete witnesses decided by the kernel | **8/8** | `checks/NonVacuity.lean` |
| 9 definition-bridge inventory | `zs`/`sgn`/`sConst`/`etaConst`/`davConst`/`kemnitzNumber` vs the paper's notions | **8 bridges, 1 real gap closed** (`kemnitzNumber n = sConst n n`) | `checks/Layer10.lean` |
| 10 bridge lemmas | the same file, written as a paper-facing record | **complete** | `LAYER10.md` (`checks/Layer10.lean`) |
| 11 name/line anchors | every `File.lean:NN` resolves to a declaration line, every ```lean block verbatim | **6/6 anchors, 6/6 blocks** | `check_paper_format.py` output |
| 13 blind re-statement | prose-only restatement by a writer who saw no Lean, compared against the signatures | **see `LAYER13.md`** | `blind/` |
| 14 declaration vs sentence | each numbered statement against its declaration | **all SAME; 5 orphan declarations; 1 prose-only paragraph** | `LAYER14.md` |
| 15 prior-art claims | each "formalised elsewhere" sentence with locator and level | **12 claims; 2 changed** | `LAYER15.md` |

Layer 12 (independent review) has its own section below and its own file, `REVIEW_TRIAGE.md`.

### Layers that are empty, and why

- **Layer 4 (conclusion mutations)** is folded into layer 2 as six of its eight cases; it is not a
  separate run, because mutating a conclusion and mutating a constant are the same experiment here
  (a proof term that must fail to elaborate).
- **Layer 12** is not empty: three model families, `REVIEW_TRIAGE.md`.

## What the Lean tree proves, and what it does not

Proves (kernel-checked, all at the pin):

1. Reiher's theorem: for `p ≥ 3`, `|X| = 4p−3`, there is a zero-sum `p`-subset (`reiher`), and
   Kemnitz's conjecture in ℤ², in `(ℤ/n)²` and in the lattice/centroid form, for every `n ≥ 1`
   (`int_kemnitz`, `zmod_kemnitz`, `lattice`), with sharpness (`kemnitz_sharp`, `kemnitzNumber_eq`).
2. `s(ℤₙ ⊕ ℤₘ) = 2n + 2m − 3` and `η(ℤₙ ⊕ ℤₘ) = 2n + m − 2` for `1 ≤ n ∣ m`
   (`sConst_eq`, `etaConst_eq`), with the extremal sequences.
3. `D(ℤₙ ⊕ ℤₘ) = n + m − 1` for `1 ≤ n ∣ m` (`davConst_eq`) — **also proved in PaperLib**, and the
   paper says so.
4. `η(ℤₙ ⊕ ℤₙ) = 3n − 2`, Gao's relation for rank two, and the signed Chevalley–Warning count.

Does **not** prove or check:

- the prose of the paper, the bibliography, or the attribution of the classical theorems;
- the prior-art search (a record in `SCOUT.md`, not a theorem);
- the exhaustive-search paragraph of §5, which is Python and is re-run here but not formalised;
- the `[PRT26]` claim (not retrieved; see `LAYER15.md`);
- anything about rank ≥ 3, inverse problems, or the higher-dimensional bounds.

## Build and gate

`lake build` → 1 807 jobs, exit 0, `Segre.Kemnitz` 57 s, `Segre.KemnitzRankTwo` 13 s,
`Segre.KemnitzDavenport` 20 s. `lake env lean Check.lean` → exit 0, 13.4 s, 25 `#check` lines and
12 `#print axioms` lines, all `propext, Classical.choice, Quot.sound`.

## The deposit, verified from its own unpack

This pack is the published deposit: https://github.com/jpbald93/kemnitz-lean, tag `v1.0.0`
(8 December 2026), with the paper and the deposit zip on the release. The paper is archived on
Zenodo at DOI `10.5281/zenodo.24984961` (concept DOI `10.5281/zenodo.24984960`). The Zenodo record
carries the 143 628 B build (sha256 `85567948…0b77`) of the same 10-page text; the copy here is
the later build `7b81076e…ffabc9`, whose bytes differ only by the PDF creation timestamp.

Pack: 69 files plus `SHA256SUMS` (the nested `lean/SHA256SUMS`, the author's own list of the shipped sources, is itself hashed here). The zip's own sha256 is recorded next to it, in
`Paper-Kemnitz-deposit.zip.sha256` (it cannot be recorded inside the pack it hashes). From a fresh `unzip` into an
empty directory: `sha256sum -c SHA256SUMS` → **69 of 69 OK**; `check_paper_format.py PAPER.md
--final --lean-tree lean --pdf …` on the unpacked copy → **0 failures, 0 warnings**; and
`lake build` on the unpacked `lean/` (with a Mathlib at the same pin) → **1 807 jobs, exit 0,
49 s**, `Segre.Kemnitz` 19 s, `Segre.KemnitzRankTwo` 8.8 s, `Segre.KemnitzDavenport` 11 s
(`verification/rebuild_unpack.log`).

The PDF shipped in the pack is `Kemnitz's conjecture in Lean 4.pdf`, 10 pages, sha256
`7b81076e0d658499bd33c8977829e1d11a483967b6e4c5033aaccaff96ffabc9`.

## Format gate

`build_house_paper.py PAPER.md --date "8 December 2026" --tree lean --out paper.tex` → 10 pages,
page 1 title page OK (title, subtitle, author block, ORCID, date, Abstract; no printed provenance
paragraph). `check_paper_format.py PAPER.md --final --lean-tree lean --pdf paper.pdf` →
**0 failures, 0 warnings**: 343-word abstract, 8 numbered sections, 20 references, the canonical AI
paragraph in order, 6/6 line anchors on declaration lines, 6/6 Lean blocks verbatim, 10-page PDF.

The hand-check sentence is in the AI paragraph on the author's confirmation, 8 December 2026
(task message 16369862): he checked each numbered statement of §2–§3 against its informal
counterpart by hand. The layer-14 table (`LAYER14.md`) is the record of that correspondence, one
numbered statement per declaration.

## Prose versus machine

| claim | status |
|---|---|
| Theorems 1.1, 1.2, Prop 2.1, Cor 3.1–3.3, Lem 3.4, Thm 3.5 | kernel-checked |
| "uses only the standard axioms" | checked for all 96 declarations |
| "no sorry/admit/native_decide" | checked by the gate's token scan |
| 1 623 lines, 96 declarations | counted (`NUMBERS.md`) |
| the fifteen-layer table | run, with each layer's log in `verification/` |
| the exhaustive search of §5 | computed, not formalised |
| prior art of §6 | searched, recorded in `SCOUT.md` |
| the first-ness claim for Kemnitz/Reiher and rank-two s and η | belief of the author after the search; the search cannot prove a negative |
| "checked each numbered statement against its informal counterpart by hand" (AI paragraph) | the author's own check, confirmed 8 December 2026; the correspondence it covers is `LAYER14.md`, one numbered statement per declaration |
