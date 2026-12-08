# Kemnitz's conjecture and the constants D, η, s of rank-two groups in Lean 4 + Mathlib (v2)

`Segre/Kemnitz.lean` (993 lines, imports only Mathlib):

- `Kemnitz.sgn_eq_zero` — signed Chevalley–Warning count: for a family `a : ι → (ZMod p)²` and
  `|X| > 3(p-1)`, the signed number `∑ (-1)^|I|` of zero-sum subsets `I ⊆ X` with `|I| ≡ c (mod p)`
  vanishes in `ZMod p`.
- `Kemnitz.sgn_ext0` — Reiher's auxiliary variable, implemented by adjoining a dummy zero point.
- `Kemnitz.cor22`, `cor23`, `cor24`, `cor26`, `cor27`, `lemma31` — Reiher's congruences
  (Ramanujan J. 13 (2007), Corollaries 2.2–2.7, Lemma 3.1); `cor27` uses double counting
  (`sum_zs_powersetCard`) and one step of Lucas' theorem.
- `Kemnitz.alon_dubiner` — `3p` points of `F_p²` with zero sum contain `p` with zero sum.
- `Kemnitz.reiher` — **Reiher's theorem** for odd primes; `Kemnitz.zmod_prime` for all primes.
- `Kemnitz.int_kemnitz` — **Kemnitz's conjecture**: any `4n - 3` lattice points contain `n` whose
  coordinate sums are divisible by `n`; `zmod_kemnitz` (in `(ZMod n)²`), `lattice` (Reiher's
  set/centroid form).
- `Kemnitz.kemnitz_sharp`, `Kemnitz.kemnitzNumber_eq` — the bound `4n - 3` is optimal:
  `s(ℤ_n ⊕ ℤ_n) = 4n - 3`.
- `Kemnitz.int_eta`, `Kemnitz.eta_sharp`, `Kemnitz.etaNumber_eq` — `η(ℤ_n ⊕ ℤ_n) = 3n - 2`.

`Segre/KemnitzRankTwo.lean` (297 lines, imports `Segre.Kemnitz` and Mathlib's Erdős–Ginzburg–Ziv):

- `Kemnitz.int_rank_two`, `zmod_rank_two` — any `2n + 2m - 3` elements of `ℤ_n ⊕ ℤ_m`, `n ∣ m`,
  contain `m` with sum zero (Kemnitz for `n` + Erdős–Ginzburg–Ziv for `m/n`).
- `Kemnitz.int_eta_rank_two` — the corresponding bound `2n + m - 2` for `η`.
- `Kemnitz.rank_two_sharp`, `Kemnitz.eta_rank_two_sharp` — the extremal sequences.
- `Kemnitz.sConst_eq`, `Kemnitz.etaConst_eq` — **`s(ℤ_n ⊕ ℤ_m) = 2n + 2m - 3` and
  `η(ℤ_n ⊕ ℤ_m) = 2n + m - 2` for `1 ≤ n ∣ m`** (Geroldinger–Halter-Koch, Thm 5.8.3), i.e. for every
  finite abelian group of rank at most two; `sConst_eq_etaConst_add` — Gao's relation.

`Segre/KemnitzDavenport.lean` (333 lines):

- `Kemnitz.dav_prime`, `Kemnitz.int_dav_sq` — `D(ℤ_p²) ≤ 2p - 1` (Chevalley–Warning) and `D(ℤ_n²) ≤ 2n - 1`.
- `Kemnitz.int_dav_rank_two`, `Kemnitz.dav_sharp`, `Kemnitz.davConst_eq` — **`D(ℤ_n ⊕ ℤ_m) = n + m - 1`
  for `1 ≤ n ∣ m`** (Olson; van Emde Boas), completing Geroldinger–Halter-Koch Thm 5.8.3;
  `etaConst_eq_davConst_add` — `η = D + n - 1`, `s = D + n + m - 2`.

`check/brute_force_davenport.py` — exhaustive check of `D` for small `(n, m)` (seconds).

`check/brute_force_constants.py` — an independent exhaustive search over multisets confirming the
values of `s` and `η` for small `(n, m)` (about 90 s in CPython).

Toolchain: Lean 4.25.0 (`lean-toolchain`), Mathlib tag `v4.25.0` (`lakefile.toml`).
Build: `lake exe cache get && lake build && lake env lean Check.lean`.
`#print axioms`: propext, Classical.choice, Quot.sound only.
`paper.pdf` / `paper.tex`: the accompanying write-up (draft).
AI assistance: the Lean code and the draft were produced with the assistance of Claude (Anthropic).
