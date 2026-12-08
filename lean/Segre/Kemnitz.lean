import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Kemnitz's conjecture (Reiher's theorem)

Every family of `4n - 3` lattice points in the plane contains `n` members whose sum is
divisible by `n` (coordinatewise), and `4n - 3` cannot be lowered. This was conjectured by
Kemnitz (1983) and proved by Reiher (Ramanujan J. 13 (2007)); we follow Reiher's proof.

As a corollary we obtain `η(ℤ_n²) = 3n - 2`.
-/

open Finset MvPolynomial

namespace Kemnitz

section prime

variable {ι : Type*} [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]

/-- `zs a s k` is the number of `k`-element subsets of `s` whose `a`-sum vanishes
(Reiher's `(k | s)`). -/
def zs (a : ι → ZMod p × ZMod p) (s : Finset ι) (k : ℕ) : ℕ :=
  #{I ∈ s.powersetCard k | ∑ i ∈ I, a i = 0}

/-- Signed count of the zero-sum subsets of `s` whose size is `≡ c (mod p)`. -/
def sgn (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p) : ZMod p :=
  ∑ I ∈ s.powerset with ((#I : ZMod p) = c ∧ ∑ i ∈ I, a i = 0), (-1 : ZMod p) ^ #I

/-! ### The support of a point of `ZMod p ^ s` -/

/-- The support of `x : s → ZMod p`, as a subset of `ι`. -/
def supp {s : Finset ι} (x : s → ZMod p) : Finset ι :=
  ({i | x i ≠ 0} : Finset s).map (Function.Embedding.subtype _)

omit [DecidableEq ι] hp in
lemma supp_subset {s : Finset ι} (x : s → ZMod p) : supp x ⊆ s := by
  intro j hj
  simp only [supp, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coe_subtype] at hj
  obtain ⟨i, -, rfl⟩ := hj
  exact i.2

omit [DecidableEq ι] hp in
lemma supp_eq_iff {s : Finset ι} (x : s → ZMod p) {I : Finset ι} (hI : I ⊆ s) :
    supp x = I ↔ ∀ i : s, (x i ≠ 0 ↔ (i : ι) ∈ I) := by
  constructor
  · rintro rfl i
    simp only [supp]
    show _ ↔ (Function.Embedding.subtype _ i) ∈ _
    rw [mem_map']
    simp
  · intro h
    ext j
    simp only [supp, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (h i).1 hi
    · intro hj
      exact ⟨⟨j, hI hj⟩, (h ⟨j, hI hj⟩).2 hj, rfl⟩

lemma card_supp_eq {s : Finset ι} {I : Finset ι} (hI : I ⊆ s) :
    #({x | supp x = I} : Finset (s → ZMod p)) = (p - 1) ^ #I := by
  classical
  rw [← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => supp_eq_iff x hI)),
    Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : s => ZMod p)
      (p := fun i c => c ≠ 0 ↔ (i : ι) ∈ I)), Fintype.card_pi]
  have h1 : ∀ i : s, Fintype.card {c : ZMod p // c ≠ 0 ↔ (i : ι) ∈ I} =
      if (i : ι) ∈ I then p - 1 else 1 := by
    intro i
    by_cases h : (i : ι) ∈ I
    · simp only [h, iff_true, if_true]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    · simp only [h, iff_false, not_not, if_false]
      exact Fintype.card_subtype_eq 0
  simp_rw [h1]
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  have : ({i | (i : ι) ∈ I} : Finset s).map (Function.Embedding.subtype _) = I := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, hI hj⟩, hj, rfl⟩
  rw [← card_map, this]

lemma card_solutions (s : Finset ι) (P : Finset ι → Prop) [DecidablePred P] :
    #({x | P (supp x)} : Finset (s → ZMod p)) = ∑ I ∈ s.powerset with P I, (p - 1) ^ #I := by
  classical
  rw [card_eq_sum_card_fiberwise (f := supp) (t := s.powerset)
    (fun x _ => mem_powerset.2 (supp_subset x)), sum_filter]
  refine sum_congr rfl fun I hI => ?_
  rw [filter_filter]
  split_ifs with hPI
  · rw [← card_supp_eq (mem_powerset.1 hI)]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hPI, h⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h1, rfl⟩
    exact hPI h1

omit [DecidableEq ι] in
lemma eval_size {s : Finset ι} (x : s → ZMod p) :
    eval x (∑ i : s, X i ^ (p - 1) : MvPolynomial s (ZMod p)) = #(supp x) := by
  simp only [map_sum, map_pow, eval_X, ZMod.pow_card_sub_one, supp, card_map]
  rw [sum_boole]

omit [DecidableEq ι] in
lemma eval_lin {s : Finset ι} (x : s → ZMod p) (w : ι → ZMod p) :
    eval x (∑ i : s, w i • X i ^ (p - 1) : MvPolynomial s (ZMod p)) = ∑ j ∈ supp x, w j := by
  simp only [map_sum, smul_eval, map_pow, eval_X, ZMod.pow_card_sub_one, supp, sum_map,
    sum_filter, mul_ite, mul_one, mul_zero, Function.Embedding.coe_subtype]

lemma cast_p_sub_one : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp.out.one_le]; simp

omit [DecidableEq ι] hp in
/-- The size polynomial `∑ X_i^{p-1} - c`. -/
noncomputable def polySize (s : Finset ι) (c : ZMod p) : MvPolynomial s (ZMod p) :=
  ∑ i : s, X i ^ (p - 1) - C c

omit [DecidableEq ι] hp in
/-- The linear polynomial `∑ w_i X_i^{p-1}`. -/
noncomputable def polyLin (s : Finset ι) (w : ι → ZMod p) : MvPolynomial s (ZMod p) :=
  ∑ i : s, w i • X i ^ (p - 1)

omit [DecidableEq ι] in
lemma totalDegree_polySize (s : Finset ι) (c : ZMod p) : (polySize s c).totalDegree ≤ p - 1 := by
  refine (totalDegree_sub_C_le _ _).trans ?_
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_X_pow _ _).le

omit [DecidableEq ι] in
lemma totalDegree_polyLin (s : Finset ι) (w : ι → ZMod p) :
    (polyLin s w).totalDegree ≤ p - 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_smul_le _ _).trans (totalDegree_X_pow _ _).le

omit [DecidableEq ι] in
lemma eval_polySize {s : Finset ι} (x : s → ZMod p) (c : ZMod p) :
    eval x (polySize s c) = #(supp x) - c := by
  rw [polySize, map_sub, eval_size, eval_C]

omit [DecidableEq ι] in
lemma eval_polyLin {s : Finset ι} (x : s → ZMod p) (w : ι → ZMod p) :
    eval x (polyLin s w) = ∑ j ∈ supp x, w j := by
  rw [polyLin, eval_lin]

/-- **Chevalley–Warning, signed form.** If `|s| > 3(p-1)`, then for every residue `c` the signed
number of zero-sum subsets of `s` of size `≡ c (mod p)` vanishes modulo `p`. -/
theorem sgn_eq_zero (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p)
    (hs : 3 * (p - 1) < #s) : sgn a s c = 0 := by
  classical
  let f : Fin 3 → MvPolynomial s (ZMod p) :=
    ![polySize s c, polyLin s (fun i => (a i).1), polyLin s (fun i => (a i).2)]
  have hdeg : ∑ j, (f j).totalDegree < Fintype.card s := by
    rw [Fintype.card_coe]
    refine lt_of_le_of_lt ?_ hs
    rw [Fin.sum_univ_three]
    have h0 := totalDegree_polySize s c
    have h1 := totalDegree_polyLin s (fun i => (a i).1)
    have h2 := totalDegree_polyLin s (fun i => (a i).2)
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    omega
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  have hsol : ∀ x : s → ZMod p, (∀ j, eval x (f j) = 0) ↔
      ((#(supp x) : ZMod p) = c ∧ ∑ i ∈ supp x, a i = 0) := by
    intro x
    simp only [Fin.forall_fin_succ, f, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [eval_polySize, sub_eq_zero, eval_polyLin, eval_polyLin, Prod.ext_iff, Prod.fst_sum,
      Prod.snd_sum]
    simp
  have hcard : Fintype.card {x : s → ZMod p // ∀ j, eval x (f j) = 0} =
      ∑ I ∈ s.powerset with ((#I : ZMod p) = c ∧ ∑ i ∈ I, a i = 0), (p - 1) ^ #I := by
    rw [Fintype.card_subtype, ← card_solutions]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact hsol x
  have hdvd' : p ∣ ∑ I ∈ s.powerset with ((#I : ZMod p) = c ∧ ∑ i ∈ I, a i = 0),
      (p - 1) ^ #I := by
    rw [← hcard]; convert hdvd using 2
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hdvd'
  push_cast [Nat.cast_sum, Nat.cast_pow] at h
  rw [cast_p_sub_one] at h
  exact h


/-! ### From signed counts to the numbers `(k | s)` -/

omit [DecidableEq ι] hp in
lemma zs_zero (a : ι → ZMod p × ZMod p) (s : Finset ι) : zs a s 0 = 1 := by
  simp [zs, powersetCard_zero, filter_singleton]

omit [DecidableEq ι] hp in
lemma zs_eq_zero_of_lt (a : ι → ZMod p × ZMod p) {s : Finset ι} {k : ℕ} (h : #s < k) :
    zs a s k = 0 := by
  simp [zs, powersetCard_eq_empty.2 h]

omit [DecidableEq ι] hp in
lemma zs_mono (a : ι → ZMod p × ZMod p) {s t : Finset ι} (h : s ⊆ t) (k : ℕ) :
    zs a s k ≤ zs a t k :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

omit [DecidableEq ι] hp in
lemma exists_of_zs_ne_zero (a : ι → ZMod p × ZMod p) {s : Finset ι} {k : ℕ}
    (h : zs a s k ≠ 0) : ∃ t ⊆ s, #t = k ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  rw [mem_filter, mem_powersetCard] at ht
  exact ⟨t, ht.1.1, ht.1.2, ht.2⟩

omit [DecidableEq ι] in
lemma sgn_eq_sum_range (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p) :
    sgn a s c = ∑ k ∈ range (#s + 1),
      if (k : ZMod p) = c then (-1 : ZMod p) ^ k * zs a s k else 0 := by
  rw [sgn, sum_filter, powerset_card_disjiUnion, sum_disjiUnion]
  refine sum_congr rfl fun k _ => ?_
  have hcard : ∀ I ∈ s.powersetCard k, #I = k := fun I hI => (mem_powersetCard.1 hI).2
  split_ifs with hk
  · rw [zs, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun I hI => ?_
    simp [hcard I hI, hk]
  · refine sum_eq_zero fun I hI => ?_
    simp [hcard I hI, hk]

omit [DecidableEq ι] in
lemma sgn_eq_sum_range' (a : ι → ZMod p × ZMod p) {s : Finset ι} (c : ZMod p) {N : ℕ}
    (hs : #s < N) :
    sgn a s c = ∑ k ∈ range N, if (k : ZMod p) = c then (-1 : ZMod p) ^ k * zs a s k else 0 := by
  rw [sgn_eq_sum_range]
  apply sum_subset (range_subset_range.2 (by omega))
  intro k _ hk'
  simp only [mem_range, not_lt] at hk'
  rw [zs_eq_zero_of_lt a (k := k) (by omega)]
  simp

omit [DecidableEq ι] in
lemma sum_range_residue (c : ZMod p) (r : ℕ) (hr : r < p) (hc : (r : ZMod p) = c)
    (g : ℕ → ZMod p) :
    ∑ k ∈ range (4 * p), (if (k : ZMod p) = c then g k else 0) =
      g r + g (p + r) + g (2 * p + r) + g (3 * p + r) := by
  have hp0 := hp.out.pos
  rw [← sum_filter, ← hc]
  have hset : (range (4 * p)).filter (fun k : ℕ => (k : ZMod p) = (r : ZMod p)) =
      (range 4).image (fun m => p * m + r) := by
    ext k
    simp only [mem_filter, mem_range, mem_image, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hr]
    constructor
    · rintro ⟨hk, hmod⟩
      refine ⟨k / p, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hp0]; linarith
      · rw [← hmod]; exact Nat.div_add_mod k p
    · rintro ⟨m, hm, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hset, sum_image]
  · simp [sum_range_succ, mul_comm]
  · intro m _ m' _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hp0 (by omega)

omit [DecidableEq ι] in
lemma odd_of_three_le (hp3 : 3 ≤ p) : Odd p :=
  hp.out.eq_two_or_odd'.resolve_left (by omega)

omit [DecidableEq ι] in
/-- Reiher's count for sizes `≡ 0 (mod p)`. -/
lemma sgn_zero_eq (a : ι → ZMod p × ZMod p) {s : Finset ι} (hp3 : 3 ≤ p) (hs : #s < 4 * p) :
    sgn a s 0 = 1 - zs a s p + zs a s (2 * p) - zs a s (3 * p) := by
  have ho := odd_of_three_le hp3
  rw [sgn_eq_sum_range' a 0 hs,
    sum_range_residue 0 0 hp.out.pos (by simp) (fun k => (-1 : ZMod p) ^ k * zs a s k)]
  have s1 : (-1 : ZMod p) ^ p = -1 := ho.neg_one_pow
  have s2 : (-1 : ZMod p) ^ (2 * p) = 1 := by rw [pow_mul]; simp
  have s3 : (-1 : ZMod p) ^ (3 * p) = -1 := by
    rw [show 3 * p = 2 * p + p by ring, pow_add, s2, s1, one_mul]
  simp only [add_zero, pow_zero, one_mul]
  rw [s1, s2, s3, zs_zero]
  push_cast
  ring

omit [DecidableEq ι] in
/-- Reiher's count for sizes `≡ -1 (mod p)`. -/
lemma sgn_neg_one_eq (a : ι → ZMod p × ZMod p) {s : Finset ι} (hp3 : 3 ≤ p)
    (hs : #s < 4 * p) :
    sgn a s (-1) = zs a s (p - 1) - zs a s (2 * p - 1) + zs a s (3 * p - 1)
      - zs a s (4 * p - 1) := by
  have ho := odd_of_three_le hp3
  have he : Even (p - 1) := by
    obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
  rw [sgn_eq_sum_range' a (-1) hs,
    sum_range_residue (-1) (p - 1) (by omega) cast_p_sub_one
      (fun k => (-1 : ZMod p) ^ k * zs a s k)]
  have e1 : p + (p - 1) = 2 * p - 1 := by omega
  have e2 : 2 * p + (p - 1) = 3 * p - 1 := by omega
  have e3 : 3 * p + (p - 1) = 4 * p - 1 := by omega
  rw [e1, e2, e3]
  have s0 : (-1 : ZMod p) ^ (p - 1) = 1 := he.neg_one_pow
  have s1 : (-1 : ZMod p) ^ (2 * p - 1) = -1 := by
    rw [← e1, pow_add, ho.neg_one_pow, s0]; ring
  have s2 : (-1 : ZMod p) ^ (3 * p - 1) = 1 := by
    rw [← e2, pow_add, pow_mul, even_two.neg_one_pow, s0]; ring
  have s3 : (-1 : ZMod p) ^ (4 * p - 1) = -1 := by
    rw [← e3, pow_add, show 3 * p = p * 3 by ring, pow_mul, ho.neg_one_pow, s0]; ring
  rw [s0, s1, s2, s3]
  ring

/-! ### Reiher's corollaries -/

/-- Corollary 2.3: `1 - (p | J) + (2p | J) ≡ 0` when `|J| ∈ {3p-2, 3p-1}`. -/
lemma cor23 (a : ι → ZMod p × ZMod p) {s : Finset ι} (hp3 : 3 ≤ p) (h1 : 3 * p - 2 ≤ #s)
    (h2 : #s ≤ 3 * p - 1) : (1 : ZMod p) - zs a s p + zs a s (2 * p) = 0 := by
  have h := sgn_eq_zero a s 0 (by omega)
  rw [sgn_zero_eq a hp3 (by omega), zs_eq_zero_of_lt a (k := 3 * p) (by omega)] at h
  simpa using h

/-- Corollary 2.4: if `|J| ∈ {3p-2, 3p-1}` and `(p | J) = 0` then `(2p | J) ≡ -1`. -/
lemma cor24 (a : ι → ZMod p × ZMod p) {s : Finset ι} (hp3 : 3 ≤ p) (h1 : 3 * p - 2 ≤ #s)
    (h2 : #s ≤ 3 * p - 1) (hv : zs a s p = 0) : (zs a s (2 * p) : ZMod p) = -1 := by
  have h := cor23 a hp3 h1 h2
  rw [hv, Nat.cast_zero] at h
  linear_combination h

/-- Corollary 2.5 (**Alon–Dubiner**): `3p` points with zero sum contain `p` points with zero
sum. -/
theorem alon_dubiner (a : ι → ZMod p × ZMod p) {J : Finset ι} (hp3 : 3 ≤ p) (hJ : #J = 3 * p)
    (hsum : ∑ i ∈ J, a i = 0) : 0 < zs a J p := by
  by_contra hv
  push_neg at hv
  have hv : zs a J p = 0 := by omega
  obtain ⟨A, hA⟩ : J.Nonempty := by rw [← card_pos]; omega
  have hJ' : #(J.erase A) = 3 * p - 1 := by rw [card_erase_of_mem hA, hJ]
  have hv' : zs a (J.erase A) p = 0 :=
    Nat.eq_zero_of_le_zero (hv ▸ zs_mono a (erase_subset A J) p)
  have h2 := cor24 a hp3 (by omega) (by omega) hv'
  have hne : zs a (J.erase A) (2 * p) ≠ 0 := by
    intro h; rw [h, Nat.cast_zero] at h2
    have : (1 : ZMod p) = 0 := by linear_combination h2
    exact one_ne_zero this
  obtain ⟨T, hT, hTc, hTs⟩ := exists_of_zs_ne_zero a hne
  have hTJ : T ⊆ J := hT.trans (erase_subset A J)
  have hmem : J \ T ∈ {I ∈ J.powersetCard p | ∑ i ∈ I, a i = 0} := by
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hTJ, hJ, hTc]; omega
    · have := sum_sdiff (f := a) hTJ
      rw [hTs, add_zero, hsum] at this
      exact this
  have : 0 < zs a J p := card_pos.2 ⟨_, hmem⟩
  omega

/-- The family extended by a dummy point `0` (used for Corollary 2.2). -/
def ext0 (a : ι → ZMod p × ZMod p) : Option ι → ZMod p × ZMod p := fun o => o.elim 0 a

omit hp in
lemma sum_powerset_map_some {M : Type*} [AddCommMonoid M] (s : Finset ι)
    (F : Finset (Option ι) → M) :
    ∑ t ∈ (s.map Function.Embedding.some).powerset, F t =
      ∑ u ∈ s.powerset, F (u.map Function.Embedding.some) := by
  refine sum_nbij' (fun t => eraseNone t) (fun u => u.map Function.Embedding.some)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powerset] at ht ⊢
    intro x hx
    rw [mem_eraseNone] at hx
    have := ht hx
    simpa using this
  · intro u hu
    rw [mem_powerset] at hu ⊢
    exact map_subset_map.2 hu
  · intro t ht
    rw [mem_powerset] at ht
    show (eraseNone t).map Function.Embedding.some = t
    rw [map_some_eraseNone]
    apply erase_eq_of_notMem
    intro h
    have := ht h
    simp at this
  · intro u _
    exact eraseNone_map_some u
  · intro t ht
    rw [mem_powerset] at ht
    congr 1
    rw [map_some_eraseNone]
    apply (erase_eq_of_notMem _).symm
    intro h
    have := ht h
    simp at this

/-- Adding a dummy zero point: the signed count for residue `c` of the extended family is the
difference of the signed counts for `c` and `c - 1`. -/
lemma sgn_ext0 (a : ι → ZMod p × ZMod p) (s : Finset ι) (c : ZMod p) :
    sgn (ext0 a) (insert none (s.map Function.Embedding.some)) c = sgn a s c - sgn a s (c - 1) := by
  have hnone : none ∉ s.map Function.Embedding.some := by simp
  rw [sgn, sum_filter, sum_powerset_insert hnone, sum_powerset_map_some, sum_powerset_map_some,
    sgn, sgn, sum_filter, sum_filter, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    simp [ext0, card_map, sum_map]
  · refine sum_congr rfl fun u _ => ?_
    have hnu : none ∉ u.map Function.Embedding.some := by simp
    rw [card_insert_of_notMem hnu, sum_insert hnu, card_map, sum_map]
    simp only [ext0, Option.elim, Function.Embedding.some_apply, zero_add, Nat.cast_add,
      Nat.cast_one]
    by_cases h : ((#u : ZMod p) + 1 = c ∧ ∑ x ∈ u, a x = 0)
    · have h' : (#u : ZMod p) = c - 1 ∧ ∑ x ∈ u, a x = 0 := ⟨by rw [← h.1]; ring, h.2⟩
      rw [if_pos h, if_pos h', pow_succ]; ring
    · have h' : ¬((#u : ZMod p) = c - 1 ∧ ∑ x ∈ u, a x = 0) := by
        rintro ⟨h1, h2⟩; exact h ⟨by rw [h1]; ring, h2⟩
      rw [if_neg h, if_neg h', neg_zero]

lemma sgn_eq_sgn_neg_one (a : ι → ZMod p × ZMod p) {s : Finset ι} (hs : 3 * (p - 1) ≤ #s) :
    sgn a s 0 = sgn a s (-1) := by
  classical
  have h := sgn_eq_zero (ext0 a) (insert none (s.map Function.Embedding.some)) 0
    (by rw [card_insert_of_notMem (by simp), card_map]; omega)
  rw [sgn_ext0, zero_sub, sub_eq_zero] at h
  exact h

/-- Corollary 2.2: if `|J| = 3p - 3` then
`1 - (p-1 | J) - (p | J) + (2p-1 | J) + (2p | J) ≡ 0`. -/
lemma cor22 (a : ι → ZMod p × ZMod p) {s : Finset ι} (hp3 : 3 ≤ p) (hs : #s = 3 * p - 3) :
    (1 : ZMod p) - zs a s (p - 1) - zs a s p + zs a s (2 * p - 1) + zs a s (2 * p) = 0 := by
  have h := sgn_eq_sgn_neg_one a (s := s) (by omega)
  rw [sgn_zero_eq a hp3 (by omega), sgn_neg_one_eq a hp3 (by omega),
    zs_eq_zero_of_lt a (k := 3 * p) (by omega), zs_eq_zero_of_lt a (k := 3 * p - 1) (by omega),
    zs_eq_zero_of_lt a (k := 4 * p - 1) (by omega)] at h
  linear_combination h

/-- Corollary 2.6: for `|X| = 4p - 3`. -/
lemma cor26 (a : ι → ZMod p × ZMod p) {X : Finset ι} (hp3 : 3 ≤ p) (hX : #X = 4 * p - 3) :
    (1 : ZMod p) - zs a X p + zs a X (2 * p) - zs a X (3 * p) = 0 ∧
    (zs a X (p - 1) : ZMod p) - zs a X (2 * p - 1) + zs a X (3 * p - 1) = 0 := by
  constructor
  · rw [← sgn_zero_eq a hp3 (by omega)]
    exact sgn_eq_zero a X 0 (by omega)
  · have h := sgn_eq_zero a X (-1) (by omega)
    rw [sgn_neg_one_eq a hp3 (by omega), zs_eq_zero_of_lt a (k := 4 * p - 1) (by omega)] at h
    simpa using h

/-! ### Double counting -/

/-- Complementation inside `Y`. -/
lemma card_filter_compl (a : ι → ZMod p × ZMod p) (Y : Finset ι) {k : ℕ} (hk : k ≤ #Y)
    (c : ZMod p × ZMod p) :
    #{B ∈ Y.powersetCard k | ∑ i ∈ B, a i = c} =
      #{D ∈ Y.powersetCard (#Y - k) | ∑ i ∈ D, a i = ∑ i ∈ Y, a i - c} := by
  refine card_nbij' (fun B => Y \ B) (fun D => Y \ D) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB ⊢
    obtain ⟨⟨hBY, hBk⟩, hBs⟩ := hB
    refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hBY, hBk]⟩, ?_⟩
    have := sum_sdiff (f := a) hBY
    rw [← this, hBs]; abel
  · intro D hD
    simp only [mem_coe, mem_filter, mem_powersetCard] at hD ⊢
    obtain ⟨⟨hDY, hDk⟩, hDs⟩ := hD
    refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hDY, hDk]; omega⟩, ?_⟩
    have := sum_sdiff (f := a) hDY
    rw [hDs] at this
    rw [← sub_eq_iff_eq_add.2 this.symm]; abel
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1.1
  · intro D hD
    simp only [mem_coe, mem_filter, mem_powersetCard] at hD
    exact Finset.sdiff_sdiff_eq_self hD.1.1

omit hp in
/-- The number of `r`-subsets of `X` containing a fixed `m`-subset. -/
lemma card_supersets {X Y : Finset ι} (hY : Y ⊆ X) {r : ℕ} (hr : #Y ≤ r) :
    #{I ∈ X.powersetCard r | Y ⊆ I} = (#X - #Y).choose (r - #Y) := by
  rw [← card_sdiff_of_subset hY, ← card_powersetCard]
  refine card_nbij' (fun I => I \ Y) (fun U => U ∪ Y) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_coe, mem_filter, mem_powersetCard] at hI ⊢
    obtain ⟨⟨hIX, hIr⟩, hYI⟩ := hI
    exact ⟨sdiff_subset_sdiff hIX (subset_refl Y), by rw [card_sdiff_of_subset hYI, hIr]⟩
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU ⊢
    obtain ⟨hUX, hUr⟩ := hU
    have hdisj : Disjoint U Y := disjoint_of_subset_left hUX sdiff_disjoint
    refine ⟨⟨union_subset (hUX.trans sdiff_subset) hY, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdisj, hUr]; omega
  · intro I hI
    simp only [mem_coe, mem_filter, mem_powersetCard] at hI
    exact sdiff_union_of_subset hI.2
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    exact union_sdiff_cancel_right (disjoint_of_subset_left hU.1 sdiff_disjoint)

omit hp in
/-- Summing `(m | I)` over all `r`-subsets `I` of `X`. -/
lemma sum_zs_powersetCard (a : ι → ZMod p × ZMod p) (X : Finset ι) {m r : ℕ} (hmr : m ≤ r) :
    ∑ I ∈ X.powersetCard r, zs a I m = (#X - m).choose (r - m) * zs a X m := by
  calc ∑ I ∈ X.powersetCard r, zs a I m
      = ∑ I ∈ X.powersetCard r, ∑ Y ∈ X.powersetCard m with ∑ i ∈ Y, a i = 0,
          if Y ⊆ I then 1 else 0 := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_boole, zs, Nat.cast_id, filter_filter]
        congr 1
        ext Y
        simp only [mem_filter, mem_powersetCard]
        have hIX := (mem_powersetCard.1 hI).1
        constructor
        · rintro ⟨⟨hYI, hYm⟩, hYs⟩; exact ⟨⟨hYI.trans hIX, hYm⟩, hYs, hYI⟩
        · rintro ⟨⟨_, hYm⟩, hYs, hYI⟩; exact ⟨⟨hYI, hYm⟩, hYs⟩
    _ = ∑ Y ∈ X.powersetCard m with ∑ i ∈ Y, a i = 0,
          ∑ I ∈ X.powersetCard r, if Y ⊆ I then 1 else 0 := sum_comm
    _ = ∑ Y ∈ X.powersetCard m with ∑ i ∈ Y, a i = 0, (#X - m).choose (r - m) := by
        refine sum_congr rfl fun Y hY => ?_
        simp only [mem_filter, mem_powersetCard] at hY
        rw [sum_boole, Nat.cast_id, ← hY.1.2]
        exact card_supersets hY.1.1 (hY.1.2 ▸ hmr)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm, zs]

omit [DecidableEq ι] in
/-- One step of Lucas' theorem, in the form needed. -/
lemma choose_cast {n k q r u v : ℕ} (hn : n = p * q + u) (hk : k = p * r + v) (hu : u < p)
    (hv : v < p) : (n.choose k : ZMod p) = ((u.choose v * q.choose r : ℕ) : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  have hp0 := hp.out.pos
  have hn1 : n % p = u := by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  have hn2 : n / p = q := by rw [hn, Nat.mul_add_div hp0, Nat.div_eq_of_lt hu, add_zero]
  have hk1 : k % p = v := by rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have hk2 : k / p = r := by rw [hk, Nat.mul_add_div hp0, Nat.div_eq_of_lt hv, add_zero]
  rwa [hn1, hn2, hk1, hk2] at h

/-- Corollary 2.7: for `|X| = 4p - 3`,
`3 - 2(p-1 | X) - 2(p | X) + (2p-1 | X) + (2p | X) ≡ 0`. -/
lemma cor27 (a : ι → ZMod p × ZMod p) {X : Finset ι} (hp3 : 3 ≤ p) (hX : #X = 4 * p - 3) :
    (3 : ZMod p) - 2 * zs a X (p - 1) - 2 * zs a X p + zs a X (2 * p - 1) + zs a X (2 * p) = 0 := by
  have hsum : ∑ I ∈ X.powersetCard (3 * p - 3), ((1 : ZMod p) - zs a I (p - 1) - zs a I p
      + zs a I (2 * p - 1) + zs a I (2 * p)) = 0 :=
    sum_eq_zero fun I hI => cor22 a hp3 (mem_powersetCard.1 hI).2
  have key : ∀ m ≤ 3 * p - 3, ∑ I ∈ X.powersetCard (3 * p - 3), (zs a I m : ZMod p) =
      (((#X - m).choose (3 * p - 3 - m) : ℕ) : ZMod p) * zs a X m := by
    intro m hm
    rw [← Nat.cast_sum, sum_zs_powersetCard a X hm, Nat.cast_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const,
    card_powersetCard, key (p - 1) (by omega), key p (by omega), key (2 * p - 1) (by omega),
    key (2 * p) (by omega), hX, nsmul_eq_mul, mul_one] at hsum
  have c0 : ((4 * p - 3).choose (3 * p - 3) : ZMod p) = 3 := by
    rw [choose_cast (q := 3) (r := 2) (u := p - 3) (v := p - 3) (by omega) (by omega)
      (by omega) (by omega)]
    simp
  have c1 : ((4 * p - 3 - (p - 1)).choose (3 * p - 3 - (p - 1)) : ZMod p) = 2 := by
    rw [choose_cast (q := 2) (r := 1) (u := p - 2) (v := p - 2) (by omega) (by omega)
      (by omega) (by omega)]
    simp
  have c2 : ((4 * p - 3 - p).choose (3 * p - 3 - p) : ZMod p) = 2 := by
    rw [choose_cast (q := 2) (r := 1) (u := p - 3) (v := p - 3) (by omega) (by omega)
      (by omega) (by omega)]
    simp
  have c3 : ((4 * p - 3 - (2 * p - 1)).choose (3 * p - 3 - (2 * p - 1)) : ZMod p) = 1 := by
    rw [choose_cast (q := 1) (r := 0) (u := p - 2) (v := p - 2) (by omega) (by omega)
      (by omega) (by omega)]
    simp
  have c4 : ((4 * p - 3 - 2 * p).choose (3 * p - 3 - 2 * p) : ZMod p) = 1 := by
    rw [choose_cast (q := 1) (r := 0) (u := p - 3) (v := p - 3) (by omega) (by omega)
      (by omega) (by omega)]
    simp
  rw [c0, c1, c2, c3, c4] at hsum
  linear_combination hsum

/-- Lemma 3.1: if `|X| = 4p - 3` and `(p | X) = 0` then `(p-1 | X) ≡ (3p-1 | X)`. -/
lemma lemma31 (a : ι → ZMod p × ZMod p) {X : Finset ι} (hp3 : 3 ≤ p) (hX : #X = 4 * p - 3)
    (hv : zs a X p = 0) : (zs a X (p - 1) : ZMod p) = zs a X (3 * p - 1) := by
  have hvY : ∀ Y ⊆ X, zs a Y p = 0 := fun Y hY =>
    Nat.eq_zero_of_le_zero (hv ▸ zs_mono a hY p)
  set χ : ZMod p := ∑ A ∈ X.powersetCard (p - 1), ∑ B ∈ X.powersetCard (p - 2),
    if ∑ i ∈ A, a i = 0 ∧ ∑ i ∈ B, a i = ∑ i ∈ X, a i ∧ Disjoint A B then 1 else 0 with hχ
  -- counting by `A`
  have h1 : χ = -(zs a X (p - 1) : ZMod p) := by
    have hA : ∀ A ∈ X.powersetCard (p - 1), (∑ B ∈ X.powersetCard (p - 2),
        if ∑ i ∈ A, a i = 0 ∧ ∑ i ∈ B, a i = ∑ i ∈ X, a i ∧ Disjoint A B then (1 : ZMod p)
          else 0) = if ∑ i ∈ A, a i = 0 then -1 else 0 := by
      intro A hA
      obtain ⟨hAX, hAc⟩ := mem_powersetCard.1 hA
      split_ifs with hA0
      · simp only [hA0, true_and]
        rw [sum_boole]
        have hset : {B ∈ X.powersetCard (p - 2) | ∑ i ∈ B, a i = ∑ i ∈ X, a i ∧ Disjoint A B} =
            {B ∈ (X \ A).powersetCard (p - 2) | ∑ i ∈ B, a i = ∑ i ∈ X, a i} := by
          ext B
          simp only [mem_filter, mem_powersetCard, subset_sdiff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3⟩
          · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3, h4.symm⟩
        have hXA : #(X \ A) = 3 * p - 2 := by
          rw [card_sdiff_of_subset hAX, hX, hAc]; omega
        have hsumXA : ∑ i ∈ X \ A, a i = ∑ i ∈ X, a i := by
          have := sum_sdiff (f := a) hAX
          rw [hA0, add_zero] at this
          exact this
        rw [hset, card_filter_compl a (X \ A) (k := p - 2) (by omega), hsumXA, sub_self, hXA,
          show 3 * p - 2 - (p - 2) = 2 * p by omega]
        exact cor24 a hp3 (by omega) (by omega) (hvY _ sdiff_subset)
      · refine sum_eq_zero fun B _ => ?_
        simp [hA0]
    rw [hχ, sum_congr rfl hA, ← sum_filter, sum_const, nsmul_eq_mul, mul_neg_one, zs]
  -- counting by `B`
  have h2 : χ = -(zs a X (3 * p - 1) : ZMod p) := by
    have hB : ∀ B ∈ X.powersetCard (p - 2), (∑ A ∈ X.powersetCard (p - 1),
        if ∑ i ∈ A, a i = 0 ∧ ∑ i ∈ B, a i = ∑ i ∈ X, a i ∧ Disjoint A B then (1 : ZMod p)
          else 0) = if ∑ i ∈ B, a i = ∑ i ∈ X, a i then -1 else 0 := by
      intro B hB
      obtain ⟨hBX, hBc⟩ := mem_powersetCard.1 hB
      split_ifs with hB0
      · simp only [hB0, true_and]
        rw [sum_boole]
        have hset : {A ∈ X.powersetCard (p - 1) | ∑ i ∈ A, a i = 0 ∧ Disjoint A B} =
            {A ∈ (X \ B).powersetCard (p - 1) | ∑ i ∈ A, a i = 0} := by
          ext A
          simp only [mem_filter, mem_powersetCard, subset_sdiff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
          · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
        have hXB : #(X \ B) = 3 * p - 1 := by
          rw [card_sdiff_of_subset hBX, hX, hBc]; omega
        have hsumXB : ∑ i ∈ X \ B, a i = 0 := by
          have := sum_sdiff (f := a) hBX
          rw [hB0] at this
          exact add_eq_right.1 this
        rw [hset, card_filter_compl a (X \ B) (k := p - 1) (by omega), hsumXB, sub_zero, hXB,
          show 3 * p - 1 - (p - 1) = 2 * p by omega]
        exact cor24 a hp3 (by omega) (by omega) (hvY _ sdiff_subset)
      · refine sum_eq_zero fun A _ => ?_
        simp [hB0]
    rw [hχ, sum_comm, sum_congr rfl hB, ← sum_filter, sum_const, nsmul_eq_mul, mul_neg_one,
      card_filter_compl a X (k := p - 2) (by omega), sub_self, hX,
      show 4 * p - 3 - (p - 2) = 3 * p - 1 by omega, zs]
  rw [h1] at h2
  exact neg_injective h2

/-- **Reiher's theorem** for odd primes: among any `4p - 3` points of `(ℤ/p)²` there are `p`
whose sum is zero. -/
theorem reiher (a : ι → ZMod p × ZMod p) {X : Finset ι} (hp3 : 3 ≤ p) (hX : #X = 4 * p - 3) :
    0 < zs a X p := by
  by_contra hv
  push_neg at hv
  have hv : zs a X p = 0 := by omega
  obtain ⟨ha, hb⟩ := cor26 a hp3 hX
  have hc := cor27 a hp3 hX
  have hd := lemma31 a hp3 hX hv
  rw [hv, Nat.cast_zero] at ha hc
  have ht : (zs a X (3 * p) : ZMod p) = -2 := by
    linear_combination -ha + hc + hb + hd
  have hne : zs a X (3 * p) ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at ht
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination ht
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd two_pos h2
    omega
  obtain ⟨J, hJX, hJc, hJs⟩ := exists_of_zs_ne_zero a hne
  have h1 := alon_dubiner a hp3 hJc hJs
  have h2 := zs_mono a hJX p
  omega

omit [DecidableEq ι] hp in
/-- The case `p = 2` (box principle). -/
lemma kemnitz_two (a : ι → ZMod 2 × ZMod 2) {X : Finset ι} (hX : #X = 5) :
    ∃ t ⊆ X, #t = 2 ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hc : #(univ : Finset (ZMod 2 × ZMod 2)) < #X := by
    rw [card_univ, hX]; decide
  obtain ⟨x, hx, y, hy, hxy, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hc (f := a) (fun _ _ => by simp)
  refine ⟨{x, y}, by simp [insert_subset_iff, hx, hy], card_pair hxy, ?_⟩
  rw [sum_pair hxy, he]
  generalize a y = z
  revert z; decide

omit [DecidableEq ι] in
/-- Kemnitz's conjecture for a prime `p`, in `(ℤ/p)²`. -/
theorem zmod_prime (a : ι → ZMod p × ZMod p) {X : Finset ι} (hX : #X = 4 * p - 3) :
    ∃ t ⊆ X, #t = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  rcases hp.out.eq_two_or_odd' with rfl | ho
  · exact kemnitz_two a hX
  · have hp3 : 3 ≤ p := by
      have := hp.out.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · exfalso; interval_cases p; exact absurd ho (by decide)
      · exact h
    exact exists_of_zs_ne_zero a (reiher a hp3 hX).ne'

end prime

section integer

variable {ι : Type*} {n : ℕ} {s : Finset ι}

/-- Kemnitz's conjecture for a prime, over `ℤ`. -/
theorem int_prime {p : ℕ} (hp : p.Prime) (a b : ι → ℤ) (hs : #s = 4 * p - 3) :
    ∃ t ⊆ s, #t = p ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  haveI := Fact.mk hp
  obtain ⟨t, hts, htc, hsum⟩ :=
    zmod_prime (p := p) (fun i => ((a i : ZMod p), (b i : ZMod p))) hs
  refine ⟨t, hts, htc, ?_, ?_⟩
  · have := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at this
    simpa [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  · have := congrArg Prod.snd hsum
    rw [Prod.snd_sum] at this
    simpa [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] using this

/-- **Kemnitz's conjecture** (Reiher's theorem). Any `4n - 3` lattice points `(a i, b i)` contain
`n` of them whose coordinate sums are both divisible by `n`. -/
theorem int_kemnitz (a b : ι → ℤ) (hs : 4 * n - 3 ≤ #s) :
    ∃ t ⊆ s, #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction n using Nat.prime_composite_induction generalizing ι with
  | zero => exact ⟨∅, by simp⟩
  | one => simpa using exists_subset_card_eq (show 1 ≤ #s by omega)
  | prime p hp =>
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
    obtain ⟨u, hut, hu⟩ := int_prime hp a b ht
    exact ⟨u, hut.trans hts, hu⟩
  | composite m hm ihm n hn ihn =>
    suffices ∀ k ≤ 4 * m - 3, ∃ 𝒜 : Finset (Finset ι), #𝒜 = k ∧
        (𝒜 : Set (Finset ι)).Pairwise _root_.Disjoint ∧
        ∀ ⦃t⦄, t ∈ 𝒜 → t ⊆ s ∧ #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i by
      obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := this _ le_rfl
      obtain ⟨ℬ, hℬ𝒜, hℬcard, hℬa, hℬb⟩ := ihm (fun t ↦ (∑ i ∈ t, a i) / n)
        (fun t ↦ (∑ i ∈ t, b i) / n) h𝒜card.ge
      refine ⟨ℬ.biUnion fun x ↦ x, biUnion_subset.2 fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).1, ?_, ?_, ?_⟩
      · rw [card_biUnion (h𝒜disj.mono hℬ𝒜), sum_const_nat fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.1,
          hℬcard]
      · rwa [sum_biUnion, Int.natCast_mul, mul_comm, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
        · exact fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.1
        · exact dvd_sum fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.1
        · exact h𝒜disj.mono hℬ𝒜
      · rwa [sum_biUnion, Int.natCast_mul, mul_comm, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
        · exact fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.2
        · exact dvd_sum fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.2
        · exact h𝒜disj.mono hℬ𝒜
    rintro k hk
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (Nat.le_of_succ_le hk)
    have : 4 * n - 3 ≤ #(s \ 𝒜.biUnion id) := by
      calc
        _ ≤ (4 * m - k) * n - 3 := by
          have : 4 ≤ 4 * m - k := by omega
          have : 4 * n ≤ (4 * m - k) * n := Nat.mul_le_mul_right n this
          omega
        _ = (4 * (m * n) - 3) - ∑ t ∈ 𝒜, #t := by
          rw [tsub_mul, mul_assoc, tsub_right_comm, sum_const_nat fun t ht ↦ (h𝒜 ht).2.1,
            h𝒜card]
        _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
        _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
    obtain ⟨t₀, ht₀, ht₀card, ht₀a, ht₀b⟩ := ihn a b this
    have : t₀ ∉ 𝒜 := by
      rintro h
      obtain rfl : n = 0 := by
        simpa [← card_eq_zero, ht₀card] using sdiff_disjoint.mono ht₀ <| subset_biUnion_of_mem id h
      omega
    refine ⟨𝒜.cons t₀ this, by rw [card_cons, h𝒜card], ?_, ?_⟩
    · simp only [cons_eq_insert, coe_insert, Set.pairwise_insert_of_symmetric symmetric_disjoint,
        mem_coe, ne_eq]
      exact ⟨h𝒜disj, fun t ht _ ↦ sdiff_disjoint.mono ht₀ <| subset_biUnion_of_mem id ht⟩
    · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp, and_assoc]
      exact ⟨ht₀.trans sdiff_subset, ht₀card, ht₀a, ht₀b, h𝒜⟩

/-- **Kemnitz's conjecture** in `(ℤ/n)²`. -/
theorem zmod_kemnitz (a : ι → ZMod n × ZMod n) (hs : 4 * n - 3 ≤ #s) :
    ∃ t ⊆ s, #t = n ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨t, hts, htc, h1, h2⟩ :=
    int_kemnitz (fun i => ((a i).1.cast : ℤ)) (fun i => ((a i).2.cast : ℤ)) hs
  refine ⟨t, hts, htc, ?_⟩
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  constructor
  · simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd] using h1
  · simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd] using h2

/-! ### Lattice-point formulation -/

/-- **Kemnitz's conjecture**, Reiher's formulation: every set of at least `4n - 3` lattice points
in the plane contains `n` points whose centroid is a lattice point. -/
theorem lattice (S : Finset (ℤ × ℤ)) (hS : 4 * n - 3 ≤ #S) :
    ∃ T ⊆ S, #T = n ∧ ∃ c : ℤ × ℤ, ∑ x ∈ T, x = n • c := by
  obtain ⟨T, hTS, hTc, h1, h2⟩ := int_kemnitz (s := S) Prod.fst Prod.snd hS
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨T, hTS, hTc, (c1, c2), ?_⟩
  ext
  · simp [Prod.fst_sum, hc1]
  · simp [Prod.snd_sum, hc2]

end integer

/-! ### Sharpness, and the constants `s(ℤ_n²)` and `η(ℤ_n²)` -/

section sharp

variable {n : ℕ}


lemma dvd_count {α : Type*} (t : Finset α) (P : α → Prop) [DecidablePred P]
    (ht : #t ≤ n) (h : (n : ℤ) ∣ ∑ x ∈ t, if P x then (1 : ℤ) else 0) :
    (∀ x ∈ t, ¬ P x) ∨ (#t = n ∧ ∀ x ∈ t, P x) := by
  rw [sum_boole] at h
  have h' : n ∣ #(t.filter P) := Int.natCast_dvd_natCast.1 h
  have hle : #(t.filter P) ≤ #t := card_filter_le t P
  rcases Nat.lt_or_ge (#(t.filter P)) n with hlt | hge
  · left
    have := Nat.eq_zero_of_dvd_of_lt h' hlt
    rw [card_eq_zero, filter_eq_empty_iff] at this
    exact this
  · right
    have hc : #(t.filter P) = #t := by omega
    exact ⟨by omega, card_filter_eq_iff.1 hc⟩

lemma same_of_dichotomy {α : Type*} {t : Finset α} {P : α → Prop} {Q : Prop}
    (h : (∀ x ∈ t, ¬ P x) ∨ (Q ∧ ∀ x ∈ t, P x)) : ∀ x ∈ t, ∀ y ∈ t, (P x ↔ P y) := by
  intro x hx y hy
  rcases h with h | ⟨-, h⟩
  · exact iff_of_false (h x hx) (h y hy)
  · exact iff_of_true (h x hx) (h y hy)

lemma card_le_of_fst_const {k m : ℕ} (t : Finset (Fin k × Fin m)) (j : Fin k)
    (h : ∀ x ∈ t, x.1 = j) : #t ≤ m := by
  have : t ⊆ {j} ×ˢ (univ : Finset (Fin m)) := by
    intro x hx
    rw [mem_product]
    exact ⟨by rw [mem_singleton]; exact h x hx, mem_univ _⟩
  simpa [card_product] using card_le_card this

/-- First coordinate of the extremal family: corners `(0,0), (1,0), (0,1), (1,1)`. -/
def cornerX (x : Fin 4 × Fin (n - 1)) : ℤ := if (x.1 : ℕ) % 2 = 1 then 1 else 0

/-- Second coordinate of the extremal family. -/
def cornerY (x : Fin 4 × Fin (n - 1)) : ℤ := if 2 ≤ (x.1 : ℕ) then 1 else 0

/-- The four corners of the unit square, each taken `n - 1` times (`4n - 4` points), contain no
`n` points whose sum is divisible by `n`. -/
theorem kemnitz_sharp (hn : 1 ≤ n) (t : Finset (Fin 4 × Fin (n - 1))) (ht : #t = n) :
    ¬ ((n : ℤ) ∣ ∑ x ∈ t, cornerX x ∧ (n : ℤ) ∣ ∑ x ∈ t, cornerY x) := by
  rintro ⟨h1, h2⟩
  have d1 := same_of_dichotomy (dvd_count t _ ht.le h1)
  have d2 := same_of_dichotomy (dvd_count t _ ht.le h2)
  obtain ⟨x₀, hx₀⟩ : t.Nonempty := by rw [← card_pos]; omega
  have hconst : ∀ x ∈ t, x.1 = x₀.1 := by
    intro x hx
    have e1 := d1 x hx x₀ hx₀
    have e2 := d2 x hx x₀ hx₀
    have l1 := x.1.isLt
    have l2 := x₀.1.isLt
    apply Fin.ext
    by_cases a1 : (x.1 : ℕ) % 2 = 1 <;> by_cases a2 : 2 ≤ (x.1 : ℕ) <;>
      simp only [a1, a2, true_iff, false_iff] at e1 e2 <;> omega
  have := card_le_of_fst_const t x₀.1 hconst
  omega

/-- First coordinate of the extremal family for `η`: `(1,0), (0,1), (1,1)`. -/
def triX (x : Fin 3 × Fin (n - 1)) : ℤ := if (x.1 : ℕ) ≠ 1 then 1 else 0

/-- Second coordinate of the extremal family for `η`. -/
def triY (x : Fin 3 × Fin (n - 1)) : ℤ := if (x.1 : ℕ) ≠ 0 then 1 else 0

/-- The points `(1,0), (0,1), (1,1)`, each taken `n - 1` times (`3n - 3` points), contain no
nonempty subfamily of at most `n` points whose sum is divisible by `n`. -/
theorem eta_sharp (hn : 1 ≤ n) (t : Finset (Fin 3 × Fin (n - 1))) (hne : t.Nonempty)
    (ht : #t ≤ n) : ¬ ((n : ℤ) ∣ ∑ x ∈ t, triX x ∧ (n : ℤ) ∣ ∑ x ∈ t, triY x) := by
  rintro ⟨h1, h2⟩
  have D1 := dvd_count t _ ht h1
  have D2 := dvd_count t _ ht h2
  obtain ⟨x₀, hx₀⟩ := hne
  have hcard : #t = n := by
    rcases D1 with H | ⟨H, -⟩
    · rcases D2 with H' | ⟨H', -⟩
      · have a := H x₀ hx₀
        have b := H' x₀ hx₀
        simp only [ne_eq, not_not] at a b
        omega
      · exact H'
    · exact H
  have d1 := same_of_dichotomy D1
  have d2 := same_of_dichotomy D2
  have hconst : ∀ x ∈ t, x.1 = x₀.1 := by
    intro x hx
    have e1 := d1 x hx x₀ hx₀
    have e2 := d2 x hx x₀ hx₀
    have l1 := x.1.isLt
    have l2 := x₀.1.isLt
    apply Fin.ext
    by_cases a1 : (x.1 : ℕ) = 1 <;> by_cases a2 : (x.1 : ℕ) = 0 <;>
      simp only [ne_eq, a1, a2, not_true, not_false_iff, true_iff, false_iff, not_not,
        one_ne_zero, zero_ne_one] at e1 e2 <;> omega
  have := card_le_of_fst_const t x₀.1 hconst
  omega

/-- The **Kemnitz number** `s(ℤ_n ⊕ ℤ_n)`: the least `m` such that any `m` lattice points contain
`n` whose sum is divisible by `n`. -/
noncomputable def kemnitzNumber (n : ℕ) : ℕ :=
  sInf {m | ∀ a b : Fin m → ℤ, ∃ t : Finset (Fin m), #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
    (n : ℤ) ∣ ∑ i ∈ t, b i}

/-- **Kemnitz's conjecture**: `s(ℤ_n ⊕ ℤ_n) = 4n - 3`. -/
theorem kemnitzNumber_eq (hn : 1 ≤ n) : kemnitzNumber n = 4 * n - 3 := by
  have mem : 4 * n - 3 ∈ {m | ∀ a b : Fin m → ℤ, ∃ t : Finset (Fin m), #t = n ∧
      (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    obtain ⟨t, -, ht⟩ := int_kemnitz (n := n) (s := univ) a b (by simp)
    exact ⟨t, ht⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  have hle : m ≤ 4 * (n - 1) := by omega
  let e : Fin m ↪ Fin 4 × Fin (n - 1) :=
    (Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding
  obtain ⟨t, htc, h1, h2⟩ := hm (fun i => cornerX (e i)) (fun i => cornerY (e i))
  apply kemnitz_sharp hn (t.map e) (by rw [card_map, htc])
  rw [sum_map, sum_map]
  exact ⟨h1, h2⟩

/-- The constant `η(ℤ_n ⊕ ℤ_n)`: the least `m` such that any `m` lattice points contain a
nonempty subfamily of at most `n` points whose sum is divisible by `n`. -/
noncomputable def etaNumber (n : ℕ) : ℕ :=
  sInf {m | ∀ a b : Fin m → ℤ, ∃ t : Finset (Fin m), t.Nonempty ∧ #t ≤ n ∧
    (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i}

/-- Any `3n - 2` lattice points contain a nonempty subfamily of at most `n` points whose sum is
divisible by `n` (Kemnitz's theorem applied after adding `n - 1` copies of the origin). -/
theorem int_eta {ι : Type*} {s : Finset ι} (a b : ι → ℤ) (hn : 1 ≤ n) (hs : 3 * n - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  let a' : ι ⊕ Fin (n - 1) → ℤ := Sum.elim a 0
  let b' : ι ⊕ Fin (n - 1) → ℤ := Sum.elim b 0
  have hs' : 4 * n - 3 ≤ #(s.disjSum (univ : Finset (Fin (n - 1)))) := by
    rw [card_disjSum, card_univ, Fintype.card_fin]; omega
  obtain ⟨t', ht's, ht'c, h1, h2⟩ := int_kemnitz a' b' hs'
  have hsum : ∀ f : ι → ℤ, ∑ i ∈ t', Sum.elim f 0 i = ∑ i ∈ t'.toLeft, f i := by
    intro f
    conv_lhs => rw [← toLeft_disjSum_toRight (u := t')]
    rw [sum_disjSum]
    simp
  have hR : #t'.toRight ≤ n - 1 := by
    simpa using card_le_card (subset_univ t'.toRight)
  have hLR := card_toLeft_add_card_toRight (u := t')
  refine ⟨t'.toLeft, (subset_disjSum.1 ht's).1, ?_, by omega, ?_, ?_⟩
  · rw [← card_pos]; omega
  · rw [← hsum]; exact h1
  · rw [← hsum]; exact h2

/-- `η(ℤ_n ⊕ ℤ_n) = 3n - 2`. -/
theorem etaNumber_eq (hn : 1 ≤ n) : etaNumber n = 3 * n - 2 := by
  have mem : 3 * n - 2 ∈ {m | ∀ a b : Fin m → ℤ, ∃ t : Finset (Fin m), t.Nonempty ∧ #t ≤ n ∧
      (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    obtain ⟨t, -, ht⟩ := int_eta (s := univ) a b hn (by simp)
    exact ⟨t, ht⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  have hle : m ≤ 3 * (n - 1) := by omega
  let e : Fin m ↪ Fin 3 × Fin (n - 1) :=
    (Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding
  obtain ⟨t, hne, htc, h1, h2⟩ := hm (fun i => triX (e i)) (fun i => triY (e i))
  apply eta_sharp hn (t.map e) (by simpa using hne) (by rw [card_map]; exact htc)
  rw [sum_map, sum_map]
  exact ⟨h1, h2⟩

/-- Gao's relation `s = η + exp - 1` for `ℤ_n ⊕ ℤ_n`. -/
theorem kemnitzNumber_eq_etaNumber_add (hn : 1 ≤ n) :
    kemnitzNumber n = etaNumber n + n - 1 := by
  rw [kemnitzNumber_eq hn, etaNumber_eq hn]; omega

end sharp

end Kemnitz
