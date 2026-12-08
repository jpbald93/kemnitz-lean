# PIN — PaperKemnitz

Archive as shipped by the author: `kemnitz-lean-v2.zip` (326 224 B), sha256
`4ca17999cc2e921b8b389b04bd911e79d524843c54a15b40f532f9b80fe5cd35` (the archive's own
`SHA256SUMS` verifies 12/12 inside the unpacked tree).
Draft: `kemnitz-lean-paper-v2.pdf`, sha256 `4f6a84262f48acfb525f757ad4ca08d6b9d91bbd0b4233ab4566ae354c46522a`
(identical to `paper.pdf` inside the archive).

Lean **4.25.0** (`leanprover/lean4:v4.25.0`), Mathlib **v4.25.0**
(`leanprover-community/mathlib4` @ `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33`).

| file | sha256 | bytes |
|---|---|---|
| `Segre.lean` | `c38652652d83a75305cefa63c3d24576f12e79c44f20887665b8712d9f19c9f1` | 79 |
| `Segre/Kemnitz.lean` | `ea8f8832d4cb879ab6de282e77b2e407ab8daa78d09afc39c3b4cde638ccf6ec` | 45 106 |
| `Segre/KemnitzRankTwo.lean` | `70ac02733e94b997135ecac51ee645d2d41f8ac175ace23f83aec845cad617cc` | 14 095 |
| `Segre/KemnitzDavenport.lean` | `c0c16a63ad061fdb58cb6b8718fbbccb43ea2c0a3fec75afe4960ada844b6f39` | 16 440 |
| `Check.lean` | `4de849413987fb9b3585434acb8709191567bcd56fc827a58d211b2b0d7bc52a` | 1 223 |
| `lakefile.toml` | `7352c9b2f3178321f9c08089ec65f0a6259669a6f3c1a0a5e34c18b9de401440` | 178 |
| `lean-toolchain` | `dbbf063fc415c8e718172605f23a8f86679a3c320eff6d3890cc009534452925` | 25 |
| `README.md` | `2d8d258e1a3583bc18c11c8c9b8253c16032e82b9c21d23df3fa5ae232686233` | 3 192 |
| `paper.tex` | `ddca6ff9fbaeba669d102cfe9a5d3d4cd458c32ddd3be77228e837bd4ba4a62f` | 26 728 |
| `paper.pdf` | `4f6a84262f48acfb525f757ad4ca08d6b9d91bbd0b4233ab4566ae354c46522a` | 339 155 |
| `check/brute_force_constants.py` | `16fa33b650538b518a8d1c29ff1369a9cc823e8d93fa2b8c365ac18f40fb95c8` | 1 056 |
| `check/brute_force_davenport.py` | `ebb5afb0ef3d015fc129864f1f69c27d0573ecd15e32b1b2555bc33d64283f65` | 688 |

Lines: `Kemnitz.lean` 993, `KemnitzRankTwo.lean` 297, `KemnitzDavenport.lean` 333 (total 1 623).
Declarations: 88 named (`def`/`lemma`/`theorem`), 24 of them printed by `Check.lean`.

Build in this workspace (`lake build`, Mathlib oleans reused from the Singer tree at the same pin):
**1 807 jobs, 2 m 01 s**, `Segre.Kemnitz` 57 s, `Segre.KemnitzRankTwo` 13 s,
`Segre.KemnitzDavenport` 20 s. `lake env lean Check.lean` 13.4 s, exit 0.
