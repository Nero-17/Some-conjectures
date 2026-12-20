import Q494.SmallPrimes

namespace Q494

/-- The three rows of the numerical table in Section 1, with least residues. -/
theorem examples56_prime_table :
    (U 3 = 1911 ∧ V 3 = 43641 ∧ U 3 % 9 = 3 ∧ V 3 % 9 = 0) ∧
    (U 5 = 15468845 ∧ V 5 = 602017675 ∧ U 5 % 25 = 20 ∧ V 5 % 25 = 0) ∧
    (U 7 = 174707360611 ∧ V 7 = 9595937915389 ∧ U 7 % 49 = 0 ∧ V 7 % 49 = 0) := by
  obtain ⟨h3, h5, h7⟩ := t2_small_prime_values
  rw [U_three, U_five, U_seven, h3, h5, h7]
  decide

/-- Initial terms used to evaluate the weighted sum at four. -/
theorem examples56_initial :
    S 0 = 1 ∧ S 1 = 37 ∧ S 2 = 1873 ∧ S 3 = 154549 := by
  norm_num [S, Finset.sum_range_succ, Nat.choose]

theorem examples56_four :
    V 4 = 4834660 ∧ V 4 = 4 * 1208665 ∧ V 4 / 4 = 1208665 := by
  rw [V_four]
  decide

end Q494
