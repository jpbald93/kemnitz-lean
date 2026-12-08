import Segre
open Finset
-- MUTATION 1: kemnitzNumber_eq with 4n-2. Must be REJECTED.
example {n : ℕ} (hn : 1 ≤ n) : Kemnitz.kemnitzNumber n = 4 * n - 2 := by
  rw [Kemnitz.kemnitzNumber_eq hn]
