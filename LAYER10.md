# Layer 10 — definition bridges

The shipped tree defines its own constants and counts. The paper identifies some of them with the
standard zero-sum constants, and the identification was not a lemma in the tree. This layer adds
the bridges as a separate file (`checks/Layer10.lean`, compiled against the tree at the pin) so that
each identification is machine-checked; it does not modify the shipped sources.

| bridge | statement | how |
|---|---|---|
| B1 | `kemnitzNumber n = sConst n n` | definitional (`rfl`): the two `sInf` sets are the same term |
| B2 | `etaNumber n = etaConst n n` | definitional (`rfl`) |
| B3 | `sConst n n = 4n − 3` for `n ≥ 1` | `sConst_eq` on the diagonal |
| B4 | the conjunctions B1 ∧ B3 | the two theorems together |
| B5 | `zs a s k = #{I ∈ s.powersetCard k | Σ_I a = 0}` | definitional (`rfl`) |
| B6 | `sgn a s c = Σ_{I, |I| ≡ c, Σ_I a = 0} (−1)^|I|` | definitional (`rfl`) |
| B7 | `kemnitzNumber 1 = 1` | `kemnitzNumber_eq` at n = 1 |
| B8 | `sConst n n = 4n−3 ∧ etaConst n n = 3n−2 ∧ davConst n n = 2n−1` | the three diagonal values |

B1 is the bridge that matters: Theorem 1.1 and Theorem 1.2 are stated with different constants,
and B1 shows they are the *same* constant on the diagonal, so `sConst n n = 4n − 3` and
`kemnitzNumber n = 4n − 3` are one statement, not two that happen to agree. `Layer10.lean`
compiles with no change to the tree; the deposit carries it in `lean/checks/`.
