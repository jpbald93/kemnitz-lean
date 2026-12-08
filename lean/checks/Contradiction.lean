import Segre
open Finset

/-!
# Layer 5 — contradiction probe

(i) Every headline is instantiated at boundary values, so a wrong constant would make one of these
fail to close. (ii) The identities are combined with each other (`s = η + m − 1`,
`η = D + n − 1`, the diagonal `sConst n n = kemnitzNumber n`) at the same values, so an
inconsistent pair would give a proof of `False` and this file would not compile.
-/

namespace KemnitzProbe

/-- bridge (also proved in `Layer10.lean`): the Kemnitz number is `sConst n n`. -/
theorem kn_eq_sConst (n : ℕ) : Kemnitz.kemnitzNumber n = Kemnitz.sConst n n := rfl

theorem v_sConst_1_1 : Kemnitz.sConst 1 1 = 1 := by
  rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_etaConst_1_1 : Kemnitz.etaConst 1 1 = 1 := by
  rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_davConst_1_1 : Kemnitz.davConst 1 1 = 1 := by
  rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_sConst_1_2 : Kemnitz.sConst 1 2 = 3 := by
  rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_etaConst_1_2 : Kemnitz.etaConst 1 2 = 2 := by
  rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_davConst_1_2 : Kemnitz.davConst 1 2 = 2 := by
  rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_sConst_2_2 : Kemnitz.sConst 2 2 = 5 := by
  rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_etaConst_2_2 : Kemnitz.etaConst 2 2 = 4 := by
  rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_davConst_2_2 : Kemnitz.davConst 2 2 = 3 := by
  rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_sConst_2_4 : Kemnitz.sConst 2 4 = 9 := by
  rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_etaConst_2_4 : Kemnitz.etaConst 2 4 = 6 := by
  rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_davConst_2_4 : Kemnitz.davConst 2 4 = 5 := by
  rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_sConst_3_6 : Kemnitz.sConst 3 6 = 15 := by
  rw [Kemnitz.sConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_etaConst_3_6 : Kemnitz.etaConst 3 6 = 10 := by
  rw [Kemnitz.etaConst_eq (by norm_num) (by norm_num) (by norm_num)]
theorem v_davConst_3_6 : Kemnitz.davConst 3 6 = 8 := by
  rw [Kemnitz.davConst_eq (by norm_num) (by norm_num) (by norm_num)]

/-- The fifteen values, all from the paper's theorem. -/
theorem values :
    Kemnitz.sConst 1 1 = 1 ∧
    Kemnitz.etaConst 1 1 = 1 ∧
    Kemnitz.davConst 1 1 = 1 ∧
    Kemnitz.sConst 1 2 = 3 ∧
    Kemnitz.etaConst 1 2 = 2 ∧
    Kemnitz.davConst 1 2 = 2 ∧
    Kemnitz.sConst 2 2 = 5 ∧
    Kemnitz.etaConst 2 2 = 4 ∧
    Kemnitz.davConst 2 2 = 3 ∧
    Kemnitz.sConst 2 4 = 9 ∧
    Kemnitz.etaConst 2 4 = 6 ∧
    Kemnitz.davConst 2 4 = 5 ∧
    Kemnitz.sConst 3 6 = 15 ∧
    Kemnitz.etaConst 3 6 = 10 ∧
    Kemnitz.davConst 3 6 = 8 :=
  ⟨v_sConst_1_1, v_etaConst_1_1, v_davConst_1_1, v_sConst_1_2, v_etaConst_1_2, v_davConst_1_2, v_sConst_2_2, v_etaConst_2_2, v_davConst_2_2, v_sConst_2_4, v_etaConst_2_4, v_davConst_2_4, v_sConst_3_6, v_etaConst_3_6, v_davConst_3_6⟩

/-- `s = η + m − 1`, `η = D + n − 1`, `s = D + n + m − 2` at the same values, and the diagonal. -/
theorem relations_consistent :
    (Kemnitz.sConst 2 4 = Kemnitz.etaConst 2 4 + 4 - 1) ∧
    (Kemnitz.etaConst 3 6 = Kemnitz.davConst 3 6 + 3 - 1) ∧
    (Kemnitz.sConst 3 6 = Kemnitz.davConst 3 6 + 3 + 6 - 2) ∧
    (Kemnitz.kemnitzNumber 4 = Kemnitz.sConst 4 4) ∧
    (Kemnitz.kemnitzNumber 4 = 13) ∧
    (Kemnitz.etaNumber 4 = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Kemnitz.sConst_eq_etaConst_add (by norm_num) (by norm_num) (by norm_num)
  · exact (Kemnitz.etaConst_eq_davConst_add (by norm_num) (by norm_num) (by norm_num)).1
  · exact (Kemnitz.etaConst_eq_davConst_add (by norm_num) (by norm_num) (by norm_num)).2
  · exact kn_eq_sConst 4
  · rw [Kemnitz.kemnitzNumber_eq (by norm_num)]
  · rw [Kemnitz.etaNumber_eq (by norm_num)]

/-- `s ≥ 1` and `η ≤ s` at the smallest group: no degenerate collapse. -/
theorem not_degenerate : 0 < Kemnitz.sConst 1 1 ∧ Kemnitz.etaConst 1 1 ≤ Kemnitz.sConst 1 1 := by
  rw [v_sConst_1_1, v_etaConst_1_1]; norm_num

end KemnitzProbe
