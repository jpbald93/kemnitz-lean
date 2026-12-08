import Segre
open Finset

/-!
# Layer 6 — hypothesis ablation

Each headline is restated with one hypothesis removed. Where the ablated statement is *false*, the
counterexample is proved here (that is the point of the layer: the hypothesis carries content).
Where no counterexample exists, the layer records the empty case instead of counting a pass.
-/

namespace KemnitzAblate

/-! ### A1 — `sConst_eq` without `n ∣ m` -/

/-- At `(n,m) = (2,3)` the defining set is **empty**: the constant family `a ≡ 1`, `b ≡ 0` has
`∑ a = 3` on every 3-subset, and `2 ∤ 3`. So `sConst 2 3 = 0` while `2·2 + 2·3 − 3 = 7`: the
divisibility hypothesis is what makes the formula say anything. -/
theorem sConst_two_three : Kemnitz.sConst 2 3 = 0 := by
  rw [Kemnitz.sConst, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_not_mem.mpr ?_)
  intro L hL
  obtain ⟨t, hc, h2, -⟩ := hL (fun _ => (1 : ℤ)) (fun _ => (0 : ℤ))
  have hsum : (∑ i ∈ t, (1 : ℤ)) = (3 : ℤ) := by simp [hc]
  rw [hsum] at h2
  norm_num at h2

/-- Consequently the ablated statement `sConst n m = 2n + 2m − 3` fails at `(2,3)`. -/
theorem sConst_formula_fails_two_three : Kemnitz.sConst 2 3 ≠ 2 * 2 + 2 * 3 - 3 := by
  rw [sConst_two_three]; norm_num

/-! ### A3 — `sgn_eq_zero` with the strict inequality weakened to `≤` -/

/-- `p = 3`, six points, residue class `c = 0`: the signed count is `1`, not `0`, so the strict
hypothesis `3(p−1) < #s` cannot be relaxed. -/
theorem sgn_vanishes_needs_strict :
    Kemnitz.sgn (p := 3) (![(0, 0), (2, 1), (2, 0), (1, 2), (2, 0), (2, 2)] : Fin 6 → ZMod 3 × ZMod 3)
      (Finset.univ : Finset (Fin 6)) 0 ≠ 0 := by
  decide

/-! ### A6 — `sConst_eq` without `1 ≤ m` -/

/-- At `m = 0` the defining set contains `0` (the empty subfamily satisfies everything), so
`sConst 2 0 = 0`, while `2·2 + 2·0 − 3 = 1`. -/
theorem sConst_zero : Kemnitz.sConst 2 0 = 0 := by
  simp only [Kemnitz.sConst]
  have h0 : (0 : ℕ) ∈ {L : ℕ | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), t.card = 0 ∧
      (2 : ℤ) ∣ ∑ i ∈ t, a i ∧ (0 : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    exact ⟨∅, by simp⟩
  exact le_antisymm (Nat.sInf_le h0) (Nat.zero_le _)

theorem sConst_formula_fails_m_zero : Kemnitz.sConst 2 0 ≠ 2 * 2 + 2 * 0 - 3 := by
  rw [sConst_zero]; norm_num

/-! ### A4 — `reiher` without `3 ≤ p`

The hypothesis is **not** needed at `p = 2`: five points of `𝔽₂²` contain two with zero sum, which
is the paper's own `kemnitz_two`. The layer records this as an empty case (no counterexample
exists), not as a pass. -/

theorem reiher_two {ι : Type*} (a : ι → ZMod 2 × ZMod 2) {X : Finset ι} (hX : X.card = 5) :
    ∃ t ⊆ X, t.card = 2 ∧ ∑ i ∈ t, a i = 0 := Kemnitz.kemnitz_two a hX

/-! ### A5 — `kemnitzNumber_eq` without `1 ≤ n`

At `n = 0` both sides are `0` (`4·0 − 3 = 0` with truncated subtraction), so the hypothesis is not
needed there either; recorded as an empty case. -/

theorem kemnitz_zero : Kemnitz.kemnitzNumber 0 = 4 * 0 - 3 := by
  simp [Kemnitz.kemnitzNumber]

end KemnitzAblate
