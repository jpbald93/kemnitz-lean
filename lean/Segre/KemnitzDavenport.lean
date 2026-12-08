import Segre.KemnitzRankTwo

/-!
# The Davenport constant of the finite abelian groups of rank at most two

For `1 ≤ n ∣ m`, `D(ℤ_n ⊕ ℤ_m) = n + m - 1` (Olson; van Emde Boas–Kruyswijk; see
Geroldinger–Halter-Koch, *Non-Unique Factorizations*, Theorem 5.8.3). Together with
`Segre/KemnitzRankTwo.lean` this gives all three constants `D`, `η`, `s` of every finite abelian
group of rank at most two.

The prime case `D(ℤ_p²) ≤ 2p - 1` is the Chevalley–Warning theorem; the general case uses
`η(ℤ_n²) = 3n - 2` (from Kemnitz's theorem) to extract short blocks.
-/

open Finset MvPolynomial

namespace Kemnitz

section prime

variable {ι : Type*} [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]

/-- `D(ℤ_p²) ≤ 2p - 1`: any `2p - 1` elements of `(ℤ/p)²` contain a nonempty zero-sum
subfamily (Chevalley–Warning). -/
theorem dav_prime (a : ι → ZMod p × ZMod p) {s : Finset ι} (hs : #s = 2 * p - 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  classical
  set f₁ := polyLin s (fun i => (a i).1)
  set f₂ := polyLin s (fun i => (a i).2)
  let zero_sol : {x : s → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0} :=
    ⟨0, by
      refine ⟨?_, ?_⟩ <;> simp [f₁, f₂, polyLin, map_sum, hp.out.one_lt, tsub_eq_zero_iff_le]⟩
  have hN₀ : 0 < Fintype.card {x : s → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0} :=
    Fintype.card_pos_iff.2 ⟨zero_sol⟩
  have hdeg : f₁.totalDegree + f₂.totalDegree < Fintype.card s := by
    have h1 : f₁.totalDegree ≤ p - 1 := totalDegree_polyLin s (fun i => (a i).1)
    have h2 : f₂.totalDegree ≤ p - 1 := totalDegree_polyLin s (fun i => (a i).2)
    have := hp.out.two_le
    rw [Fintype.card_coe, hs]
    omega
  have hpN := char_dvd_card_solutions_of_add_lt p hdeg
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.out.one_lt.trans_le <| Nat.le_of_dvd hN₀ hpN) zero_sol
  refine ⟨supp x.1, supp_subset _, ?_, ?_⟩
  · have : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    refine ⟨i, ?_⟩
    simp only [supp, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨i, hi, rfl⟩
  · have e1 := x.2.1
    have e2 := x.2.2
    rw [eval_polyLin] at e1 e2
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨e1, e2⟩

end prime

section integer

variable {ι : Type*} {s : Finset ι}

theorem int_dav_prime {p : ℕ} (hp : p.Prime) (a b : ι → ℤ) (hs : #s = 2 * p - 1) :
    ∃ t ⊆ s, t.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  haveI := Fact.mk hp
  obtain ⟨t, hts, htn, hsum⟩ :=
    dav_prime (p := p) (fun i => ((a i : ZMod p), (b i : ZMod p))) hs
  refine ⟨t, hts, htn, ?_, ?_⟩
  · have := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at this
    simpa [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  · have := congrArg Prod.snd hsum
    rw [Prod.snd_sum] at this
    simpa [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd] using this

/-- `D(ℤ_n²) ≤ 2n - 1`: any `2n - 1` lattice points contain a nonempty subfamily whose
coordinate sums are both divisible by `n`. -/
theorem int_dav_sq {n : ℕ} (hn : 1 ≤ n) (a b : ι → ℤ) (hs : 2 * n - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction n using Nat.prime_composite_induction generalizing ι with
  | zero => omega
  | one =>
    obtain ⟨i, hi⟩ : s.Nonempty := by rw [← card_pos]; omega
    exact ⟨{i}, by simpa using hi, singleton_nonempty i, by simp, by simp⟩
  | prime p hp =>
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
    obtain ⟨u, hut, hu⟩ := int_dav_prime hp a b ht
    exact ⟨u, hut.trans hts, hu⟩
  | composite x hx ihx y hy ihy =>
    -- short blocks
    have hA : ∀ j ≤ 2 * y - 2, ∃ 𝒜 : Finset (Finset ι), #𝒜 = j ∧
        (𝒜 : Set (Finset ι)).Pairwise _root_.Disjoint ∧
        ∀ ⦃t⦄, t ∈ 𝒜 → t ⊆ s ∧ t.Nonempty ∧ #t ≤ x ∧ (x : ℤ) ∣ ∑ i ∈ t, a i ∧
          (x : ℤ) ∣ ∑ i ∈ t, b i := by
      intro j hj
      induction j with
      | zero => exact ⟨∅, by simp⟩
      | succ j ih =>
      obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (Nat.le_of_succ_le hj)
      have hjx : j * x + 3 * x ≤ 2 * (x * y) := by
        have : j + 3 ≤ 2 * y := by omega
        nlinarith
      have hsz : ∑ t ∈ 𝒜, #t ≤ j * x := by
        calc ∑ t ∈ 𝒜, #t ≤ ∑ _t ∈ 𝒜, x := sum_le_sum fun t ht => (h𝒜 ht).2.2.1
          _ = j * x := by rw [sum_const, h𝒜card, smul_eq_mul]
      have hle : 3 * x - 2 ≤ #s - ∑ t ∈ 𝒜, #t := by
        clear ih h𝒜 h𝒜disj
        omega
      have : 3 * x - 2 ≤ #(s \ 𝒜.biUnion id) := by
        calc
          _ ≤ #s - ∑ t ∈ 𝒜, #t := hle
          _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
          _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
      obtain ⟨t₀, ht₀, ht₀ne, ht₀card, ht₀a, ht₀b⟩ := int_eta a b (by omega) this
      have hnot : t₀ ∉ 𝒜 := by
        intro h
        obtain ⟨i, hi⟩ := ht₀ne
        have h1 := (mem_sdiff.1 (ht₀ hi)).2
        exact h1 (mem_biUnion.2 ⟨t₀, h, hi⟩)
      refine ⟨𝒜.cons t₀ hnot, by rw [card_cons, h𝒜card], ?_, ?_⟩
      · simp only [cons_eq_insert, coe_insert, Set.pairwise_insert_of_symmetric symmetric_disjoint,
          mem_coe, ne_eq]
        exact ⟨h𝒜disj, fun t ht _ ↦ sdiff_disjoint.mono ht₀ <| subset_biUnion_of_mem id ht⟩
      · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp, and_assoc]
        exact ⟨ht₀.trans sdiff_subset, ht₀ne, ht₀card, ht₀a, ht₀b, h𝒜⟩
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := hA _ le_rfl
    -- the last block
    have hsz : ∑ t ∈ 𝒜, #t ≤ (2 * y - 2) * x := by
      calc ∑ t ∈ 𝒜, #t ≤ ∑ _t ∈ 𝒜, x := sum_le_sum fun t ht => (h𝒜 ht).2.2.1
        _ = (2 * y - 2) * x := by rw [sum_const, h𝒜card, smul_eq_mul]
    have hyx : (2 * y - 2) * x + 2 * x ≤ 2 * (x * y) := by
      have : 2 * y - 2 + 2 = 2 * y := by omega
      nlinarith
    have hR : 2 * x - 1 ≤ #(s \ 𝒜.biUnion id) := by
      calc
        _ ≤ #s - ∑ t ∈ 𝒜, #t := by omega
        _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
        _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
    obtain ⟨tf, htf, htfne, htfa, htfb⟩ := ihx (by omega) a b hR
    have hnot : tf ∉ 𝒜 := by
      intro h
      obtain ⟨i, hi⟩ := htfne
      exact (mem_sdiff.1 (htf hi)).2 (mem_biUnion.2 ⟨tf, h, hi⟩)
    set 𝒞 := 𝒜.cons tf hnot with h𝒞
    have h𝒞card : #𝒞 = 2 * y - 1 := by rw [h𝒞, card_cons, h𝒜card]; omega
    have h𝒞disj : (𝒞 : Set (Finset ι)).Pairwise _root_.Disjoint := by
      simp only [h𝒞, cons_eq_insert, coe_insert,
        Set.pairwise_insert_of_symmetric symmetric_disjoint, mem_coe, ne_eq]
      exact ⟨h𝒜disj, fun t ht _ ↦ sdiff_disjoint.mono htf <| subset_biUnion_of_mem id ht⟩
    have h𝒞 : ∀ ⦃t⦄, t ∈ 𝒞 → t ⊆ s ∧ t.Nonempty ∧ (x : ℤ) ∣ ∑ i ∈ t, a i ∧
        (x : ℤ) ∣ ∑ i ∈ t, b i := by
      intro t ht
      rw [h𝒞, cons_eq_insert, mem_insert] at ht
      rcases ht with rfl | ht
      · exact ⟨htf.trans sdiff_subset, htfne, htfa, htfb⟩
      · exact ⟨(h𝒜 ht).1, (h𝒜 ht).2.1, (h𝒜 ht).2.2.2⟩
    obtain ⟨ℬ, hℬ𝒞, hℬne, hℬa, hℬb⟩ := ihy (by omega) (fun t ↦ (∑ i ∈ t, a i) / x)
      (fun t ↦ (∑ i ∈ t, b i) / x) h𝒞card.ge
    refine ⟨ℬ.biUnion fun t ↦ t, biUnion_subset.2 fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).1, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hℬne
      obtain ⟨i, hi⟩ := (h𝒞 (hℬ𝒞 ht)).2.1
      exact ⟨i, mem_biUnion.2 ⟨t, ht, hi⟩⟩
    · rwa [sum_biUnion, Int.natCast_mul, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
      · exact fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.1
      · exact dvd_sum fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.1
      · exact h𝒞disj.mono hℬ𝒞
    · rwa [sum_biUnion, Int.natCast_mul, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
      · exact fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.2
      · exact dvd_sum fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.2
      · exact h𝒞disj.mono hℬ𝒞

/-- **`D(ℤ_n ⊕ ℤ_{nk}) ≤ n + nk - 1`.** -/
theorem int_dav_rank_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (a b : ι → ℤ)
    (hs : n + n * k - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ ((n * k : ℕ) : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  have hA : ∀ j ≤ k - 1, ∃ 𝒜 : Finset (Finset ι), #𝒜 = j ∧
      (𝒜 : Set (Finset ι)).Pairwise _root_.Disjoint ∧
      ∀ ⦃t⦄, t ∈ 𝒜 → t ⊆ s ∧ t.Nonempty ∧ #t ≤ n ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
        (n : ℤ) ∣ ∑ i ∈ t, b i := by
    intro j hj
    induction j with
    | zero => exact ⟨∅, by simp⟩
    | succ j ih =>
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (Nat.le_of_succ_le hj)
    have hjn : j * n + 2 * n ≤ n * k := by
      have : j + 2 ≤ k := by omega
      nlinarith
    have hsz : ∑ t ∈ 𝒜, #t ≤ j * n := by
      calc ∑ t ∈ 𝒜, #t ≤ ∑ _t ∈ 𝒜, n := sum_le_sum fun t ht => (h𝒜 ht).2.2.1
        _ = j * n := by rw [sum_const, h𝒜card, smul_eq_mul]
    have hle : 3 * n - 2 ≤ #s - ∑ t ∈ 𝒜, #t := by
      clear ih h𝒜 h𝒜disj
      omega
    have : 3 * n - 2 ≤ #(s \ 𝒜.biUnion id) := by
      calc
        _ ≤ #s - ∑ t ∈ 𝒜, #t := hle
        _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
        _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
    obtain ⟨t₀, ht₀, ht₀ne, ht₀card, ht₀a, ht₀b⟩ := int_eta a b hn this
    have hnot : t₀ ∉ 𝒜 := by
      intro h
      obtain ⟨i, hi⟩ := ht₀ne
      exact (mem_sdiff.1 (ht₀ hi)).2 (mem_biUnion.2 ⟨t₀, h, hi⟩)
    refine ⟨𝒜.cons t₀ hnot, by rw [card_cons, h𝒜card], ?_, ?_⟩
    · simp only [cons_eq_insert, coe_insert, Set.pairwise_insert_of_symmetric symmetric_disjoint,
        mem_coe, ne_eq]
      exact ⟨h𝒜disj, fun t ht _ ↦ sdiff_disjoint.mono ht₀ <| subset_biUnion_of_mem id ht⟩
    · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp, and_assoc]
      exact ⟨ht₀.trans sdiff_subset, ht₀ne, ht₀card, ht₀a, ht₀b, h𝒜⟩
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := hA _ le_rfl
  have hsz : ∑ t ∈ 𝒜, #t ≤ (k - 1) * n := by
    calc ∑ t ∈ 𝒜, #t ≤ ∑ _t ∈ 𝒜, n := sum_le_sum fun t ht => (h𝒜 ht).2.2.1
      _ = (k - 1) * n := by rw [sum_const, h𝒜card, smul_eq_mul]
  have hkn : (k - 1) * n + n = n * k := by
    have : k - 1 + 1 = k := by omega
    nlinarith
  have hR : 2 * n - 1 ≤ #(s \ 𝒜.biUnion id) := by
    calc
      _ ≤ #s - ∑ t ∈ 𝒜, #t := by omega
      _ ≤ #s - #(𝒜.biUnion id) := by gcongr; exact card_biUnion_le
      _ ≤ #(s \ 𝒜.biUnion id) := le_card_sdiff ..
  obtain ⟨tf, htf, htfne, htfa, htfb⟩ := int_dav_sq hn a b hR
  have hnot : tf ∉ 𝒜 := by
    intro h
    obtain ⟨i, hi⟩ := htfne
    exact (mem_sdiff.1 (htf hi)).2 (mem_biUnion.2 ⟨tf, h, hi⟩)
  set 𝒞 := 𝒜.cons tf hnot with h𝒞
  have h𝒞card : #𝒞 = k := by rw [h𝒞, card_cons, h𝒜card]; omega
  have h𝒞disj : (𝒞 : Set (Finset ι)).Pairwise _root_.Disjoint := by
    simp only [h𝒞, cons_eq_insert, coe_insert,
      Set.pairwise_insert_of_symmetric symmetric_disjoint, mem_coe, ne_eq]
    exact ⟨h𝒜disj, fun t ht _ ↦ sdiff_disjoint.mono htf <| subset_biUnion_of_mem id ht⟩
  have h𝒞 : ∀ ⦃t⦄, t ∈ 𝒞 → t ⊆ s ∧ t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
      (n : ℤ) ∣ ∑ i ∈ t, b i := by
    intro t ht
    rw [h𝒞, cons_eq_insert, mem_insert] at ht
    rcases ht with rfl | ht
    · exact ⟨htf.trans sdiff_subset, htfne, htfa, htfb⟩
    · exact ⟨(h𝒜 ht).1, (h𝒜 ht).2.1, (h𝒜 ht).2.2.2⟩
  -- `D(ℤ_k) ≤ k`, from the case `n = 1` of `int_eta_rank_two`
  obtain ⟨ℬ, hℬ𝒞, hℬne, -, -, hℬb⟩ := int_eta_rank_two (n := 1) (m := k) le_rfl hk (one_dvd k)
    (fun _ ↦ 0) (fun t ↦ (∑ i ∈ t, b i) / n) (s := 𝒞) (by omega)
  refine ⟨ℬ.biUnion fun t ↦ t, biUnion_subset.2 fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).1, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hℬne
    obtain ⟨i, hi⟩ := (h𝒞 (hℬ𝒞 ht)).2.1
    exact ⟨i, mem_biUnion.2 ⟨t, ht, hi⟩⟩
  · rw [sum_biUnion (h𝒞disj.mono hℬ𝒞)]
    exact dvd_sum fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.1
  · rwa [sum_biUnion, Int.natCast_mul, ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
    · exact fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.2
    · exact dvd_sum fun t ht ↦ (h𝒞 <| hℬ𝒞 ht).2.2.2
    · exact h𝒞disj.mono hℬ𝒞

end integer

section constants

variable {n m : ℕ}

/-- First coordinate of the extremal family for `D(ℤ_n ⊕ ℤ_m)`: `(1,0)^{n-1} (0,1)^{m-1}`. -/
def dvA : Fin (n - 1) ⊕ Fin (m - 1) → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Second coordinate of the extremal family for `D(ℤ_n ⊕ ℤ_m)`. -/
def dvB : Fin (n - 1) ⊕ Fin (m - 1) → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The `n + m - 2` points `(1,0)^{n-1} (0,1)^{m-1}` have no nonempty subfamily summing to zero in
`ℤ_n ⊕ ℤ_m`. -/
theorem dav_sharp (t : Finset (Fin (n - 1) ⊕ Fin (m - 1))) (hne : t.Nonempty) :
    ¬ ((n : ℤ) ∣ ∑ x ∈ t, dvA (n := n) (m := m) x ∧ (m : ℤ) ∣ ∑ x ∈ t, dvB x) := by
  rintro ⟨h1, h2⟩
  rw [dvA, sum_elim] at h1
  rw [dvB, sum_elim] at h2
  simp only [sum_const_zero, sum_const, nsmul_eq_mul, mul_one, zero_add, add_zero] at h1 h2
  have hL : #t.toLeft ≤ n - 1 := by simpa using card_le_card (subset_univ t.toLeft)
  have hR : #t.toRight ≤ m - 1 := by simpa using card_le_card (subset_univ t.toRight)
  have hLR := card_toLeft_add_card_toRight (u := t)
  have hpos : 0 < #t := card_pos.2 hne
  have d1 : #t.toLeft = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h1) (by omega)
  have d2 : #t.toRight = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · omega
    · exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h2) (by omega)
  omega

/-- The **Davenport constant** `D(ℤ_n ⊕ ℤ_m)`. -/
noncomputable def davConst (n m : ℕ) : ℕ :=
  sInf {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧
    (m : ℤ) ∣ ∑ i ∈ t, b i}

/-- **`D(ℤ_n ⊕ ℤ_m) = n + m - 1`** for `1 ≤ n ∣ m`. -/
theorem davConst_eq (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) : davConst n m = n + m - 1 := by
  have mem : n + m - 1 ∈ {L | ∀ a b : Fin L → ℤ, ∃ t : Finset (Fin L), t.Nonempty ∧
      (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (m : ℤ) ∣ ∑ i ∈ t, b i} := by
    intro a b
    obtain ⟨k, rfl⟩ := hnm
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hm
      · exact h
    obtain ⟨t, -, ht⟩ := int_dav_rank_two (s := univ) hn hk a b (by simp)
    exact ⟨t, ht⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  intro L hL
  by_contra hlt
  push_neg at hlt
  have hcard : Fintype.card (Fin (n - 1) ⊕ Fin (m - 1)) = (n - 1) + (m - 1) := by simp
  have hLe : L ≤ (n - 1) + (m - 1) := by omega
  let e : Fin L ↪ Fin (n - 1) ⊕ Fin (m - 1) :=
    (Fin.castLEEmb hLe).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  obtain ⟨t, hne, h1, h2⟩ := hL (fun i => dvA (e i)) (fun i => dvB (e i))
  apply dav_sharp (t.map e) (by simpa using hne)
  rw [sum_map, sum_map]
  exact ⟨h1, h2⟩

/-- `D(ℤ_n ⊕ ℤ_n) = 2n - 1`. -/
theorem davConst_sq (hn : 1 ≤ n) : davConst n n = 2 * n - 1 := by
  rw [davConst_eq hn hn dvd_rfl]; omega

/-- The three constants of a rank-two group are related by `η = D + n - 1` and `s = D + n + m - 2`
(`1 ≤ n ∣ m`). -/
theorem etaConst_eq_davConst_add (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) :
    etaConst n m = davConst n m + n - 1 ∧ sConst n m = davConst n m + n + m - 2 := by
  rw [etaConst_eq hn hm hnm, sConst_eq hn hm hnm, davConst_eq hn hm hnm]; omega

end constants

end Kemnitz
