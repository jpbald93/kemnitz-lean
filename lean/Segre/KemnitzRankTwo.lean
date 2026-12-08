import Segre.Kemnitz
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# The constants `s` and `η` of all finite abelian groups of rank at most two

For `1 ≤ n ∣ m`, the group `ℤ_n ⊕ ℤ_m` satisfies
`s(ℤ_n ⊕ ℤ_m) = 2n + 2m - 3` and `η(ℤ_n ⊕ ℤ_m) = 2n + m - 2`
(see Geroldinger–Halter-Koch, *Non-Unique Factorizations*, Theorem 5.8.3). The upper bound for
`s` combines Kemnitz's conjecture for `n` with the Erdős–Ginzburg–Ziv theorem for `m / n`.

Elements of `ℤ_n ⊕ ℤ_m` are represented by pairs of integers `(a i, b i)`; a subfamily has sum
zero in the group iff `n ∣ ∑ a` and `m ∣ ∑ b`.
-/

open Finset

namespace Kemnitz

section upper

variable {ι : Type*} {s : Finset ι}

/-- **Upper bound for rank two.** Any `2n + 2nk - 3` lattice points contain `nk` of them whose
first coordinates sum to a multiple of `n` and whose second coordinates sum to a multiple of
`nk`. -/
theorem int_rank_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (a b : ι → ℤ)
    (hs : 2 * n + 2 * (n * k) - 3 ≤ #s) :
    ∃ t ⊆ s, #t = n * k ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ ((n * k : ℕ) : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  suffices ∀ j ≤ 2 * k - 1, ∃ 𝒜 : Finset (Finset ι), #𝒜 = j ∧
      (𝒜 : Set (Finset ι)).Pairwise _root_.Disjoint ∧
      ∀ ⦃t⦄, t ∈ 𝒜 → t ⊆ s ∧ #t = n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i by
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := this _ le_rfl
    obtain ⟨ℬ, hℬ𝒜, hℬcard, hℬ⟩ :=
      Int.erdos_ginzburg_ziv (n := k) (fun t ↦ (∑ i ∈ t, b i) / n) h𝒜card.ge
    refine ⟨ℬ.biUnion fun x ↦ x, biUnion_subset.2 fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).1, ?_, ?_, ?_⟩
    · rw [card_biUnion (h𝒜disj.mono hℬ𝒜), sum_const_nat fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.1,
        hℬcard, mul_comm]
    · rw [sum_biUnion (h𝒜disj.mono hℬ𝒜)]
      exact dvd_sum fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.1
    · rwa [sum_biUnion, Int.natCast_mul, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
      · exact fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.2
      · exact dvd_sum fun t ht ↦ (h𝒜 <| hℬ𝒜 ht).2.2.2
      · exact h𝒜disj.mono hℬ𝒜
  rintro j hj
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j ih =>
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (Nat.le_of_succ_le hj)
  have hjn : j * n + 2 * n ≤ 2 * (n * k) := by
    have : j + 2 ≤ 2 * k := by omega
    nlinarith
  have : 4 * n - 3 ≤ #(s \ 𝒜.biUnion id) := by
    calc
      _ ≤ (2 * n + 2 * (n * k) - 3) - ∑ t ∈ 𝒜, #t := by
        rw [sum_const_nat fun t ht ↦ (h𝒜 ht).2.1, h𝒜card]; omega
      _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
      _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
  obtain ⟨t₀, ht₀, ht₀card, ht₀a, ht₀b⟩ := int_kemnitz a b this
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

/-- The same statement in the group `ℤ_n ⊕ ℤ_m`, `n ∣ m`: any `2n + 2m - 3` elements contain
`m` elements with sum zero. -/
theorem zmod_rank_two {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m)
    (a : ι → ZMod n × ZMod m) (hs : 2 * n + 2 * m - 3 ≤ #s) :
    ∃ t ⊆ s, #t = m ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨k, rfl⟩ := hnm
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm
    · exact h
  obtain ⟨t, hts, htc, h1, h2⟩ :=
    int_rank_two hn hk (fun i => ((a i).1.cast : ℤ)) (fun i => ((a i).2.cast : ℤ)) hs
  refine ⟨t, hts, htc, ?_⟩
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  constructor
  · simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd] using h1
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n * k)).2 h2
    simpa [Int.cast_sum, ZMod.intCast_cast] using h

/-- **`η` upper bound for rank two.** Any `2n + m - 2` lattice points, `n ∣ m`, contain a nonempty
subfamily of at most `m` points with `n ∣ ∑ a` and `m ∣ ∑ b`. -/
theorem int_eta_rank_two {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) (a b : ι → ℤ)
    (hs : 2 * n + m - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ m ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (m : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  obtain ⟨k, rfl⟩ := hnm
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm
    · exact h
  let a' : ι ⊕ Fin (n * k - 1) → ℤ := Sum.elim a 0
  let b' : ι ⊕ Fin (n * k - 1) → ℤ := Sum.elim b 0
  have hs' : 2 * n + 2 * (n * k) - 3 ≤ #(s.disjSum (univ : Finset (Fin (n * k - 1)))) := by
    rw [card_disjSum, card_univ, Fintype.card_fin]; omega
  obtain ⟨t', ht's, ht'c, h1, h2⟩ := int_rank_two hn hk a' b' hs'
  have hsum : ∀ f : ι → ℤ, ∑ i ∈ t', Sum.elim f 0 i = ∑ i ∈ t'.toLeft, f i := by
    intro f
    conv_lhs => rw [← toLeft_disjSum_toRight (u := t')]
    rw [sum_disjSum]
    simp
  have hR : #t'.toRight ≤ n * k - 1 := by
    simpa using card_le_card (subset_univ t'.toRight)
  have hLR := card_toLeft_add_card_toRight (u := t')
  refine ⟨t'.toLeft, (subset_disjSum.1 ht's).1, ?_, by omega, ?_, ?_⟩
  · rw [← card_pos]; omega
  · rw [← hsum]; exact h1
  · rw [← hsum]; exact_mod_cast h2

end upper

section lower

variable {n m : ℕ}

lemma eq_zero_or_eq_of_dvd_of_lt {x d : ℕ} (h : d ∣ x) (hx : x < 2 * d) : x = 0 ∨ x = d := by
  obtain ⟨c, rfl⟩ := h
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · have : c < 2 := by nlinarith
    interval_cases c <;> simp

lemma fin_two_cast {α : Type*} (y : Fin 2 × α) :
    (((y.1 : ℕ) : ℤ)) = if y.1 = 1 then 1 else 0 := by
  rcases y with ⟨j, z⟩
  fin_cases j <;> simp

/-- For a finset of `Fin 2 × Fin r`, the number of elements with first coordinate `1`, and
bounds on both fibres. -/
lemma fin_two_split {r : ℕ} (u : Finset (Fin 2 × Fin r)) :
    #u = #(u.filter (fun y => y.1 = 1)) + #(u.filter (fun y => ¬ y.1 = 1)) ∧
    #(u.filter (fun y => y.1 = 1)) ≤ r ∧ #(u.filter (fun y => ¬ y.1 = 1)) ≤ r := by
  refine ⟨(filter_card_add_filter_neg_card_eq_card _).symm, ?_, ?_⟩
  · exact card_le_of_fst_const _ 1 (fun x hx => (mem_filter.1 hx).2)
  · refine card_le_of_fst_const _ 0 (fun x hx => ?_)
    have := (mem_filter.1 hx).2
    rcases x with ⟨j, z⟩
    fin_cases j <;> simp_all

lemma sum_fin_two_cast {r : ℕ} (u : Finset (Fin 2 × Fin r)) :
    ∑ y ∈ u, (((y.1 : ℕ) : ℤ)) = #(u.filter (fun y => y.1 = 1)) := by
  simp_rw [fin_two_cast]
  rw [sum_boole]

lemma sum_elim {α β : Type*} (t : Finset (α ⊕ β)) (f : α → ℤ) (g : β → ℤ) :
    ∑ x ∈ t, Sum.elim f g x = ∑ x ∈ t.toLeft, f x + ∑ x ∈ t.toRight, g x := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := t)]
  rw [sum_disjSum]
  simp

/-- First coordinate of the extremal family for `s(ℤ_n ⊕ ℤ_m)`:
`(0,0)^{m-1} (0,1)^{m-1} (1,0)^{n-1} (1,1)^{n-1}`. -/
def rkA : (Fin 2 × Fin (m - 1)) ⊕ (Fin 2 × Fin (n - 1)) → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Second coordinate of the extremal family for `s(ℤ_n ⊕ ℤ_m)`. -/
def rkB : (Fin 2 × Fin (m - 1)) ⊕ (Fin 2 × Fin (n - 1)) → ℤ :=
  Sum.elim (fun y => ((y.1 : ℕ) : ℤ)) (fun y => ((y.1 : ℕ) : ℤ))

/-- The `2n + 2m - 4` points `(0,0)^{m-1} (0,1)^{m-1} (1,0)^{n-1} (1,1)^{n-1}` contain no `m`
points summing to zero in `ℤ_n ⊕ ℤ_m` (for `1 ≤ n ≤ m`). -/
theorem rank_two_sharp (hn : 1 ≤ n) (hnm : n ≤ m) (t : Finset ((Fin 2 × Fin (m - 1)) ⊕
    (Fin 2 × Fin (n - 1)))) (ht : #t = m) :
    ¬ ((n : ℤ) ∣ ∑ x ∈ t, rkA (n := n) (m := m) x ∧ (m : ℤ) ∣ ∑ x ∈ t, rkB x) := by
  rintro ⟨h1, h2⟩
  rw [rkA, sum_elim] at h1
  rw [rkB, sum_elim, sum_fin_two_cast, sum_fin_two_cast] at h2
  simp only [sum_const_zero, sum_const, nsmul_eq_mul, mul_one, zero_add] at h1
  have hLR := card_toLeft_add_card_toRight (u := t)
  obtain ⟨eL, bL1, bL0⟩ := fin_two_split t.toLeft
  obtain ⟨eR, bR1, bR0⟩ := fin_two_split t.toRight
  have d1 := eq_zero_or_eq_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h1) (by omega)
  have h2' : m ∣ #(t.toLeft.filter (fun y => y.1 = 1)) + #(t.toRight.filter (fun y => y.1 = 1)) :=
    Int.natCast_dvd_natCast.1 (by exact_mod_cast h2)
  have d2 := eq_zero_or_eq_of_dvd_of_lt h2' (by omega)
  omega

/-- First coordinate of the extremal family for `η(ℤ_n ⊕ ℤ_m)`:
`(0,1)^{m-1} (1,0)^{n-1} (1,1)^{n-1}`. -/
def etA : Fin (m - 1) ⊕ (Fin 2 × Fin (n - 1)) → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Second coordinate of the extremal family for `η(ℤ_n ⊕ ℤ_m)`. -/
def etB : Fin (m - 1) ⊕ (Fin 2 × Fin (n - 1)) → ℤ :=
  Sum.elim (fun _ => 1) (fun y => ((y.1 : ℕ) : ℤ))

/-- The `2n + m - 3` points `(0,1)^{m-1} (1,0)^{n-1} (1,1)^{n-1}` contain no nonempty subfamily
of at most `m` points summing to zero in `ℤ_n ⊕ ℤ_m` (for `1 ≤ n ≤ m`). -/
theorem eta_rank_two_sharp (hn : 1 ≤ n) (hnm : n ≤ m)
    (t : Finset (Fin (m - 1) ⊕ (Fin 2 × Fin (n - 1)))) (hne : t.Nonempty) (ht : #t ≤ m) :
    ¬ ((n : ℤ) ∣ ∑ x ∈ t, etA (n := n) (m := m) x ∧ (m : ℤ) ∣ ∑ x ∈ t, etB x) := by
  rintro ⟨h1, h2⟩
  rw [etA, sum_elim] at h1
  rw [etB, sum_elim, sum_fin_two_cast] at h2
  simp only [sum_const_zero, sum_const, nsmul_eq_mul, mul_one, zero_add] at h1 h2
  have hLR := card_toLeft_add_card_toRight (u := t)
  have hne' : 0 < #t := card_pos.2 hne
  have bL : #t.toLeft ≤ m - 1 := by simpa using card_le_card (subset_univ t.toLeft)
  obtain ⟨eR, bR1, bR0⟩ := fin_two_split t.toRight
  have d1 := eq_zero_or_eq_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h1) (by omega)
  have h2' : m ∣ #t.toLeft + #(t.toRight.filter (fun y => y.1 = 1)) :=
    Int.natCast_dvd_natCast.1 (by exact_mod_cast h2)
  have d2 := eq_zero_or_eq_of_dvd_of_lt h2' (by omega)
  omega

end lower

section constants

/-- The **Erdős–Ginzburg–Ziv constant** `s(ℤ_n ⊕ ℤ_m)`. -/
noncomputable def sConst (n m : ℕ) : ℕ :=
  sInf {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), #t = m ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
    (m : ℤ) ∣ ∑ i ∈ t, b i}

/-- The constant `η(ℤ_n ⊕ ℤ_m)`. -/
noncomputable def etaConst (n m : ℕ) : ℕ :=
  sInf {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), t.Nonempty ∧ #t ≤ m ∧
    (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (m : ℤ) ∣ ∑ i ∈ t, b i}

variable {n m : ℕ}

/-- **`s(ℤ_n ⊕ ℤ_m) = 2n + 2m - 3`** for `1 ≤ n ∣ m`. -/
theorem sConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : sConst n m = 2 * n + 2 * m - 3 := by
  have hle : n ≤ m := Nat.le_of_dvd hm hnm
  have mem : 2 * n + 2 * m - 3 ∈ {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), #t = m ∧
      (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (m : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    obtain ⟨k, rfl⟩ := hnm
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hm
      · exact h
    obtain ⟨t, -, ht⟩ := int_rank_two (s := univ) hn hk a b (by simp)
    exact ⟨t, ht⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  intro L hL
  by_contra hlt
  push_neg at hlt
  have hcard : Fintype.card ((Fin 2 × Fin (m - 1)) ⊕ (Fin 2 × Fin (n - 1))) =
      2 * (m - 1) + 2 * (n - 1) := by simp
  have hLe : L ≤ 2 * (m - 1) + 2 * (n - 1) := by omega
  let e : Fin L ↪ (Fin 2 × Fin (m - 1)) ⊕ (Fin 2 × Fin (n - 1)) :=
    (Fin.castLEEmb hLe).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  obtain ⟨t, htc, h1, h2⟩ := hL (fun i => rkA (e i)) (fun i => rkB (e i))
  apply rank_two_sharp hn hle (t.map e) (by rw [card_map, htc])
  rw [sum_map, sum_map]
  exact ⟨h1, h2⟩

/-- **`η(ℤ_n ⊕ ℤ_m) = 2n + m - 2`** for `1 ≤ n ∣ m`. -/
theorem etaConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : etaConst n m = 2 * n + m - 2 := by
  have hle : n ≤ m := Nat.le_of_dvd hm hnm
  have mem : 2 * n + m - 2 ∈ {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), t.Nonempty ∧
      #t ≤ m ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (m : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    obtain ⟨t, -, ht⟩ := int_eta_rank_two (s := univ) hn hm hnm a b (by simp)
    exact ⟨t, ht⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  intro L hL
  by_contra hlt
  push_neg at hlt
  have hcard : Fintype.card (Fin (m - 1) ⊕ (Fin 2 × Fin (n - 1))) = (m - 1) + 2 * (n - 1) := by
    simp
  have hLe : L ≤ (m - 1) + 2 * (n - 1) := by omega
  let e : Fin L ↪ Fin (m - 1) ⊕ (Fin 2 × Fin (n - 1)) :=
    (Fin.castLEEmb hLe).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  obtain ⟨t, hne, htc, h1, h2⟩ := hL (fun i => etA (e i)) (fun i => etB (e i))
  apply eta_rank_two_sharp hn hle (t.map e) (by simpa using hne) (by rw [card_map]; exact htc)
  rw [sum_map, sum_map]
  exact ⟨h1, h2⟩

/-- Gao's relation `s(G) = η(G) + exp(G) - 1` for every `G = ℤ_n ⊕ ℤ_m`, `1 ≤ n ∣ m`. -/
theorem sConst_eq_etaConst_add (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) :
    sConst n m = etaConst n m + m - 1 := by
  rw [sConst_eq hn hm hnm, etaConst_eq hn hm hnm]; omega

/-- Cyclic groups as the case `n = 1`: `s(ℤ_m) = 2m - 1` (Erdős–Ginzburg–Ziv) and
`η(ℤ_m) = m`. -/
theorem sConst_one (hm : 1 ≤ m) : sConst 1 m = 2 * m - 1 := by
  rw [sConst_eq le_rfl hm (one_dvd m)]; omega

theorem etaConst_one (hm : 1 ≤ m) : etaConst 1 m = m := by
  rw [etaConst_eq le_rfl hm (one_dvd m)]; omega

end constants

end Kemnitz
