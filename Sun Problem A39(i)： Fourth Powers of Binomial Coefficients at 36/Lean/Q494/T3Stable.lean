import Q494.T3Quotient

namespace Q494
open A202750 AddMonoidAlgebra Filter

/-- The index m means that the geometric reciprocal retains m+7 terms. -/
noncomputable def t3PartialCT (n m : ℕ) : ℚ :=
  let g := t3inv (toL lr_x36) (-1/432 : ℚ) (4,0,0) 1 5 m
  let A := single 0 (1/729 : ℚ) * toL lR1_x36 * g
  let B := single 0 (1/729 : ℚ) * toL lR2_x36 * g
  let C := single 0 (1/729 : ℚ) * toL lR3_x36 * g
  ct ((toL (lL 36) : L ℚ) ^ n * (7 - (th px A + th py B + th pz C)))

theorem t3_partial_stable (n m : ℕ) (hm : n ≤ m) :
    t3PartialCT n m = t3QuotientCT n := by
  rw [← t3_quotient_formula]
  symm
  unfold t3PartialCT
  dsimp only
  apply t3_ct_sum
  intro _ k hk
  exact t3spec m k (hk.trans hm)

/-- The constant term of the formal geometric expansion is its eventual value. -/
theorem t3_geometric_quotient (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, t3PartialCT n m = (Q494.V (n+1) : ℚ) / ((n : ℚ)+1) := by
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (t3_partial_stable n m hm).trans (t3_quotient_formula n).symm

end Q494
