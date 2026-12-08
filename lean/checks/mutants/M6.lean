import Segre
open Finset
-- MUTATION 6: reiher with conclusion 2 ≤ zs (stronger). Must be REJECTED.
example {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime] (a : ι → ZMod p × ZMod p)
    {X : Finset ι} (hp3 : 3 ≤ p) (hX : X.card = 4 * p - 3) :
    2 ≤ Kemnitz.zs a X p := by
  have := Kemnitz.reiher a hp3 hX
  omega
