# NUMBERS — every count in `PAPER.md`, and the command that produced it

Run 2026-12-08 on this machine (2 vCPU, 7 GB) with Lean 4.25.0 and Mathlib v4.25.0
(`1ccd71f89c`), Mathlib oleans reused from an existing build at the same pin.

| number in the paper | value | command |
|---|---|---|
| lines, `Segre/Kemnitz.lean` | 993 | `wc -l src/kemnitz-lean/Segre/Kemnitz.lean` |
| lines, `Segre/KemnitzRankTwo.lean` | 297 | `wc -l src/kemnitz-lean/Segre/KemnitzRankTwo.lean` |
| lines, `Segre/KemnitzDavenport.lean` | 333 | `wc -l src/kemnitz-lean/Segre/KemnitzDavenport.lean` |
| total lines | 1 623 | sum of the three |
| declarations in the tree | 96 | `python3 - <<'EOF'` regex count of `^(theorem|lemma|def)` over the three files (see `checks/Axioms.lean`, 96 `#print axioms` lines) |
| build jobs | 1 807 | `lake build` log, `checks/evidence/build_last.log` |
| module times | 57 s, 13 s, 20 s | the same log |
| headline theorems printing standard axioms | 12 | `lake env lean Check.lean` (`#print axioms` block) |
| declarations all standard | 96 | `checks/evidence/axioms_last.log` |
| statement mutations rejected | 8 of 8 | `for f in checks/mutants/M*.lean; do lake env lean $f; done` |
| hypothesis ablations | 4 necessity results, 2 empty | `checks/Ablate.lean` |
| non-vacuity witnesses | 8 | `checks/NonVacuity.lean` |
| definition bridges | 8 | `checks/Layer10.lean` |
| brute-force pairs for s and η | 8 | `check/brute_force_constants.py`, output in `verification/brute_force_constants.log` |
| brute-force pairs for D | 9 | `check/brute_force_davenport.py`, output in `verification/brute_force_davenport.log` |
| brute-force run time | 3 m 48 s (s, η) / 5 s (D) | the `time` line of each run |

## Two numbers that were wrong in the draft and are corrected

1. **"checks in about 20 seconds"** (draft §7): on this two-core machine the three modules take
   57 + 13 + 20 = 90 s after the Mathlib oleans are present, i.e. about a minute and a half. The
   paper now says "about a minute and a half on two cores".
2. **"about 90 s in CPython"** (draft's `check/brute_force_constants.py` comment): the script takes
   3 m 48 s here for its eight pairs. The comment is corrected in the deposit's copy and the paper
   does not repeat the figure.

## Values the brute force produced (all agree with Theorem 1.2)

`s` and `η`: (1,1) 1,1; (1,2) 3,2; (1,3) 5,3; (1,4) 7,4; (2,2) 5,4; (2,4) 9,6; (3,3) 9,7; (2,6) 13,8.
`D`: (1,1) 1; (1,2) 2; (1,5) 5; (2,2) 3; (2,4) 5; (3,3) 5; (2,6) 7; (3,6) 8; (4,4) 7.
