import Segre
-- MUTATION 4: davConst_eq with n+m. Must be REJECTED.
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ∣ m) :
    Kemnitz.davConst n m = n + m := by
  rw [Kemnitz.davConst_eq hn hm hnm]
