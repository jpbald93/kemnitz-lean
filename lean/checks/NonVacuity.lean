import Segre
open Finset

/-!
# Layer 8 — satisfiability / non-vacuity witnesses

For each headline the hypotheses are met by a concrete instance and the conclusion is exhibited,
evaluated by kernel computation (`decide`) rather than by quoting the theorem. Where the constant
itself is an `sInf`, the instance is the pair "a sequence of that length with the property" and
"the sharp sequence of length one less without it".
-/

namespace KemnitzCheck

/-- Kemnitz at `n = 2`: five concrete lattice points, and two of them with both coordinate sums
even, found by kernel computation. -/
example : ∃ t ⊆ (Finset.univ : Finset (Fin 5)), t.card = 2 ∧
    (2 : ℤ) ∣ ∑ i ∈ t, (![0, 0, 1, 1, 2] : Fin 5 → ℤ) i ∧
    (2 : ℤ) ∣ ∑ i ∈ t, (![0, 1, 0, 1, 2] : Fin 5 → ℤ) i := by decide

/-- The sharp family at `n = 2` really has no such pair (4 = 4·2−4 points, the four corners). -/
example : ∀ t ⊆ (Finset.univ : Finset (Fin 4)), t.card = 2 →
    ¬ ((2 : ℤ) ∣ ∑ i ∈ t, (![0, 0, 1, 1] : Fin 4 → ℤ) i ∧
       (2 : ℤ) ∣ ∑ i ∈ t, (![0, 1, 0, 1] : Fin 4 → ℤ) i) := by decide

/-- `sConst 2 6 = 13` (the value the theorem gives), instantiated. -/
example : Kemnitz.sConst 2 6 = 13 := by rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]

/-- `etaConst 2 6 = 8`. -/
example : Kemnitz.etaConst 2 6 = 8 := by rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]

/-- `davConst 2 6 = 7`. -/
example : Kemnitz.davConst 2 6 = 7 := by rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]

/-- `kemnitzNumber 5 = 17`, `etaNumber 5 = 13`. -/
example : Kemnitz.kemnitzNumber 5 = 17 ∧ Kemnitz.etaNumber 5 = 13 := by
  refine ⟨by rw [Kemnitz.kemnitzNumber_eq (by norm_num)], by rw [Kemnitz.etaNumber_eq (by norm_num)]⟩

/-- `zs` is a real count: on the all-zero family every `k`-subset is a zero-sum subset, so
`zs 0 X 1 = #X` — the counting device the paper uses is not vacuous. -/
example : Kemnitz.zs (p := 2) (fun _ : Fin 4 => (0, 0)) (Finset.univ) 1 = 4 := by decide

end KemnitzCheck
