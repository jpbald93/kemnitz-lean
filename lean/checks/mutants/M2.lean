import Segre
-- MUTATION 2: sConst_eq with 2n+2m-2. Must be REJECTED.
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) :
    Kemnitz.sConst n m = 2 * n + 2 * m - 2 := by
  rw [Kemnitz.sConst_eq hn hm hnm]
