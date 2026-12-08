import Segre
-- MUTATION 3: etaConst_eq with 2n+m-1. Must be REJECTED.
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) :
    Kemnitz.etaConst n m = 2 * n + m - 1 := by
  rw [Kemnitz.etaConst_eq hn hm hnm]
