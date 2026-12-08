import Segre
open Finset
-- MUTATION 7: sgn_eq_zero with non-strict hypothesis 3*(p-1) <= s.card (stronger). Must be REJECTED.
example {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime] (a : ι → ZMod p × ZMod p)
    (s : Finset ι) (c : ZMod p) (hs : 3 * (p - 1) ≤ s.card) : Kemnitz.sgn a s c = 0 := by
  exact Kemnitz.sgn_eq_zero a s c hs
