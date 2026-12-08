# Deposit — Kemnitz's conjecture in Lean 4

This pack contains the paper, its Lean development, and the records of every check that was run on
it. It is self-verifying: `sha256sum -c SHA256SUMS` from a fresh unpack lists every file as OK, and
the Lean tree in `lean/` rebuilds at its pin.

The paper formalises Kemnitz's conjecture in Lean 4 following Reiher's argument, with the matching
lower bound, and the zero-sum constants s, η and D of finite abelian groups of rank at most two. The
Davenport constant of every rank-two group, and the rank-two values of s and η, are **already
formalised** in the DeepMind PaperLib library (`google-deepmind/formal-papers`, pin `e40841e`), and
its exact values for `(ℤ/2^a)^r` and `(ℤ/3)^r` give Kemnitz's conjecture for n a power of two or
n = 3. The paper says so in §6 and claims only the first proof for general n — a search finding —
and no priority over the mathematics (`GATE.md`, `SCOUT.md`).

## What is here

| file or directory | what it is |
|---|---|
| `Kemnitz's conjecture in Lean 4.pdf` | the paper, 10 pages, house format |
| `PAPER.md` | the source of the paper |
| `paper.tex`, `BUILD_COMMAND.txt`, `build_house_paper.py` | the typeset source and the command that built the PDF |
| `SCOUT.md` | the prior-art search record: archives, queries, hit counts, dates, locators |
| `GATE.md` | the claim sheet and the per-claim verdict, signed before this pipeline touched the tree |
| `STATEMENT_SHEET.md` | the Lean signature of every numbered statement, from `#check` at the pin |
| `VERIFICATION.md` | what was checked, layer by layer, and what is prose |
| `NUMBERS.md` | every count in the paper and the command that produced it |
| `LAYER10.md`, `LAYER13.md`, `LAYER14.md`, `LAYER15.md` | the bridge record, the blind restatement, the declaration-versus-sentence table, the prior-art claims |
| `REVIEW_TRIAGE.md` | every reviewer finding, applied or declined with a reason |
| `reviews/` | the reviewer prompts and the raw reports |
| `blind/` | the prose given to the blind writer and its restatement |
| `PIN.md` | the pin: toolchain, Mathlib commit, file hashes, build times |
| `verification/` | the raw logs: build, gate, axioms (all 96), `#check`, lint, brute force, the rebuild from this pack |
| `lean/` | the Lean development at the pin, plus `checks/` — the gate script, the mutation files, the ablation, the non-vacuity witnesses, the bridges |

## Rebuild the Lean tree

```
cd lean
lake exe cache get      # Mathlib v4.25.0 oleans, or a local Mathlib at the same commit
lake build              # 1 807 jobs, exit 0
lake env lean Check.lean
```

`lean/check/` holds the two Python brute-force scripts; they take about four minutes.

## Rebuild the paper

```
python3 build_house_paper.py PAPER.md --date "8 December 2026" --tree lean --out paper.tex
```

`check_paper_format.py PAPER.md --final --lean-tree lean --pdf "Kemnitz's conjecture in Lean 4.pdf"`
reports **0 failures, 0 warnings**: the canonical AI paragraph including the hand-check sentence
is present verbatim, all anchors and Lean blocks resolve, and page 1 is the house title page.

## Publication

This repository **is** the published deposit, tag `v1.0.0` (8 December 2026):
https://github.com/jpbald93/kemnitz-lean.

The paper is archived on Zenodo at DOI **10.5281/zenodo.24984961** (concept DOI
10.5281/zenodo.24984960), published 8 December 2026 under CC BY 4.0. That record carries the paper
PDF (143 628 B, sha256 `85567948…0b77`, the same 10-page text as this copy); the deposit zip is
here, on the release of tag `v1.0.0`.
