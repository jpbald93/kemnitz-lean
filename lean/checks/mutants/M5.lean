import Segre
open Finset
-- MUTATION 5: int_kemnitz with conclusion t.card = n+1 (stronger). Must be REJECTED.
example {ι : Type*} {n : ℕ} {s : Finset ι} (a b : ι → ℤ) (hs : 4 * n - 3 ≤ s.card) :
    ∃ t ⊆ s, t.card = n + 1 ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  obtain ⟨t, hts, htc, h1, h2⟩ := Kemnitz.int_kemnitz a b hs
  exact ⟨t, hts, by omega, h1, h2⟩
