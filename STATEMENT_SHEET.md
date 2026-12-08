# Statement sheet — PaperKemnitz

Ground truth for the reviewers: the Lean signature of every statement the paper numbers, quoted
from `lake env lean Check.lean` on the tree at the pin (Lean 4.25.0, Mathlib v4.25.0 `1ccd71f89c`).
`#print axioms` on each of them reports exactly `propext, Classical.choice, Quot.sound`.

| paper | Lean name | signature |
|---|---|---|
| Thm 1.1 | `Kemnitz.int_kemnitz` | `∀ {ι : Type*} {n : ℕ} {s : Finset ι} (a b : ι → ℤ), 4 * n - 3 ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ↑n ∣ ∑ i ∈ t, a i ∧ ↑n ∣ ∑ i ∈ t, b i` |
| Thm 1.1 (sharp) | `Kemnitz.kemnitz_sharp` | `∀ {n : ℕ}, 1 ≤ n → ∀ (t : Finset (Fin 4 × Fin (n - 1))), t.card = n → ¬(↑n ∣ ∑ x ∈ t, cornerX x ∧ ↑n ∣ ∑ x ∈ t, cornerY x)` |
| Thm 1.1 (constant) | `Kemnitz.kemnitzNumber_eq` | `∀ {n : ℕ}, 1 ≤ n → kemnitzNumber n = 4 * n - 3` |
| Prop 2.1 | `Kemnitz.sgn_eq_zero` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p), 3 * (p - 1) < s.card → sgn a s c = 0` |
| Cor 3.1(a) | `Kemnitz.cor22` | `3 ≤ p → J.card = 3 * p - 3 → … ≡ 0` (five ρ terms) |
| Cor 3.1(b) | `Kemnitz.cor23`, `Kemnitz.cor24` | `3 * p - 2 ≤ J.card → J.card ≤ 3 * p - 1 → … ≡ 0`; `… → zs a J p = 0 → zs a J (2*p) ≡ -1` |
| Cor 3.2 | `Kemnitz.alon_dubiner` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) {J : Finset ι}, 3 ≤ p → J.card = 3 * p → ∑ i ∈ J, a i = 0 → 0 < zs a J p` |
| Cor 3.3(a) | `Kemnitz.cor26` | `3 ≤ p → X.card = 4 * p - 3 → (1 - v + z - t = 0) ∧ (u - w + s = 0)` |
| Cor 3.3(b) | `Kemnitz.cor27` | `3 ≤ p → X.card = 4 * p - 3 → 3 - 2u - 2v + w + z ≡ 0` |
| Lem 3.4 | `Kemnitz.lemma31` | `3 ≤ p → X.card = 4 * p - 3 → zs a X p = 0 → zs a X (p-1) ≡ zs a X (3*p-1)` |
| Thm 3.5 | `Kemnitz.reiher` | `∀ {ι} [DecidableEq ι] {p} [Fact p.Prime] (a : ι → ZMod p × ZMod p) {X : Finset ι}, 3 ≤ p → X.card = 4 * p - 3 → 0 < zs a X p` |
| §4 (p = 2) | `Kemnitz.kemnitz_two` | `X.card = 5 → ∃ t ⊆ X, t.card = 2 ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.zmod_prime` | `p prime → X.card = 4 * p - 3 → ∃ t ⊆ X, t.card = p ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.int_prime` | `p.Prime → s.card = 4 * p - 3 → ∃ t ⊆ s, t.card = p ∧ ↑p ∣ Σa ∧ ↑p ∣ Σb` |
| §4 | `Kemnitz.zmod_kemnitz` | `∀ a : ι → ZMod n × ZMod n, 4 * n - 3 ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0` |
| §4 | `Kemnitz.lattice` | `∀ (S : Finset (ℤ × ℤ)), 4 * n - 3 ≤ S.card → ∃ T ⊆ S, T.card = n ∧ ∃ c, ∑ x ∈ T, x = n • c` |
| §4 | `Kemnitz.int_eta` | `1 ≤ n → 3 * n - 2 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ n ∧ ↑n ∣ Σa ∧ ↑n ∣ Σb` |
| §4 | `Kemnitz.eta_sharp` | `1 ≤ n → t.Nonempty → t.card ≤ n → ¬(↑n ∣ Σ triX ∧ ↑n ∣ Σ triY)` |
| §4 | `Kemnitz.etaNumber_eq` | `∀ {n}, 1 ≤ n → etaNumber n = 3 * n - 2` |
| Thm 1.2 (s) | `Kemnitz.int_rank_two` | `1 ≤ n → 1 ≤ k → 2 * n + 2 * (n * k) - 3 ≤ s.card → ∃ t ⊆ s, t.card = n * k ∧ ↑n ∣ Σa ∧ ↑(n*k) ∣ Σb` |
| Thm 1.2 (s) | `Kemnitz.sConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → sConst n m = 2 * n + 2 * m - 3` |
| Thm 1.2 (η) | `Kemnitz.int_eta_rank_two` | `1 ≤ n → 1 ≤ m → n ∣ m → 2 * n + m - 2 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ m ∧ ↑n ∣ Σa ∧ ↑m ∣ Σb` |
| Thm 1.2 (η) | `Kemnitz.etaConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → etaConst n m = 2 * n + m - 2` |
| sharpness | `Kemnitz.rank_two_sharp`, `Kemnitz.eta_rank_two_sharp` | the extremal families of §4 |
| §4 (D) | `Kemnitz.dav_prime` | `s.card = 2 * p - 1 → ∃ t ⊆ s, t.Nonempty ∧ Σ_{i∈t} a i = 0` in `ZMod p × ZMod p` |
| §4 (D) | `Kemnitz.int_dav_sq` | `1 ≤ n → 2 * n - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ↑n ∣ Σa ∧ ↑n ∣ Σb` |
| §4 (D) | `Kemnitz.int_dav_rank_two` | `1 ≤ n → 1 ≤ k → n + n * k - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ↑n ∣ Σa ∧ ↑(n*k) ∣ Σb` |
| §4 (D) | `Kemnitz.dav_sharp` | `t.Nonempty → ¬(↑n ∣ Σ dvA ∧ ↑m ∣ Σ dvB)` |
| Thm 1.2 (D) | `Kemnitz.davConst_eq` | `1 ≤ n → 1 ≤ m → n ∣ m → davConst n m = n + m - 1` |
| §4 (relations) | `Kemnitz.sConst_eq_etaConst_add` | `1 ≤ n → 1 ≤ m → n ∣ m → sConst n m = etaConst n m + m - 1` |
| §4 (relations) | `Kemnitz.etaConst_eq_davConst_add` | `… → etaConst n m = davConst n m + n - 1 ∧ sConst n m = davConst n m + n + m - 2` |
| §4 (relations) | `Kemnitz.kemnitzNumber_eq_etaNumber_add` | `1 ≤ n → kemnitzNumber n = etaNumber n + n - 1` |
| §5 (bridge, added) | `Kemnitz.kemnitzNumber_eq_sConst` | `kemnitzNumber n = sConst n n` (rfl) |

Ranges, not signatures: `cor22`/`cor23`/`cor24`/`cor26`/`cor27` abbreviate u, v, w, z, s, t, so
their exact statements are read from the tree at the anchors given in §3 of the paper.
