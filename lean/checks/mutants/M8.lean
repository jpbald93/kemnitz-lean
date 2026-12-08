import Segre
-- MUTATION 8: sConst_eq without the divisibility hypothesis. Must be REJECTED.
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Kemnitz.sConst n m = 2 * n + 2 * m - 3 := by
  rw [Kemnitz.sConst_eq hn hm]
