import Segre
open Finset

/-!
# Layer 10 — bridges between definitions the paper uses and definitions the file introduces

The shipped tree defines its own constants (`kemnitzNumber`, `etaNumber`, `sConst`, `etaConst`,
`davConst`, `zs`, `sgn`). The paper identifies some of them with standard zero-sum constants
without a lemma doing it. These bridges are added by the pipeline (they do not modify the shipped
sources) so that the identifications the prose makes are machine-checked.
-/

namespace Kemnitz

-- B1: the Kemnitz number is the EGZ constant of ℤ_n ⊕ ℤ_n (the `n = m` case of `sConst`).
theorem kemnitzNumber_eq_sConst (n : ℕ) : kemnitzNumber n = sConst n n := rfl

-- B2: η(ℤ_n ⊕ ℤ_n) computed by `etaNumber` is `etaConst n n`.
theorem etaNumber_eq_etaConst (n : ℕ) : etaNumber n = etaConst n n := rfl

-- B3: Theorem 1.1 and Theorem 1.2 agree on the diagonal.
theorem sConst_self (n : ℕ) (hn : 1 ≤ n) : sConst n n = 4 * n - 3 := by
  rw [sConst_eq hn hn dvd_rfl]; ring_nf

-- B4: the same through `kemnitzNumber_eq`.
theorem kemnitzNumber_eq_sConst_eq (n : ℕ) (hn : 1 ≤ n) :
    kemnitzNumber n = sConst n n ∧ sConst n n = 4 * n - 3 :=
  ⟨kemnitzNumber_eq_sConst n, sConst_self n hn⟩

-- B5: `zs` is the count the paper denotes ρ_k(X).
theorem zs_eq_count {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (a : ι → ZMod p × ZMod p) (s : Finset ι) (k : ℕ) :
    zs a s k = #{I ∈ s.powersetCard k | ∑ i ∈ I, a i = 0} := rfl

-- B6: `sgn` is the signed sum S_c the paper defines.
theorem sgn_eq_sum {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p) :
    sgn a s c = ∑ I ∈ s.powerset with ((#I : ZMod p) = c ∧ ∑ i ∈ I, a i = 0), (-1 : ZMod p) ^ #I := rfl

-- B7: `kemnitzNumber 1` is the EGZ constant of the trivial group, i.e. 1.
theorem kemnitzNumber_one : kemnitzNumber 1 = 1 := by rw [kemnitzNumber_eq le_rfl]

-- B8: the three rank-two constants agree with their group-theoretic values on the diagonal.
theorem rank_two_constants_self (n : ℕ) (hn : 1 ≤ n) :
    sConst n n = 4 * n - 3 ∧ etaConst n n = 3 * n - 2 ∧ davConst n n = 2 * n - 1 := by
  refine ⟨sConst_self n hn, ?_, ?_⟩
  · rw [etaConst_eq hn hn dvd_rfl]; ring_nf
  · rw [davConst_eq hn hn dvd_rfl]; ring_nf

end Kemnitz
