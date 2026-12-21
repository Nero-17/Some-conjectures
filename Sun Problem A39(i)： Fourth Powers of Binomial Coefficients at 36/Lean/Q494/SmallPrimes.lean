import Q494.T1

namespace Q494

theorem t1_small_prime_values :
    (9 : ℤ) ∣ U 3 - 3 ∧ (25 : ℤ) ∣ U 5 - 20 ∧
    jacobiSym (-30) 7 = -1 ∧ (49 : ℤ) ∣ U 7 :=
  ⟨U_three_mod_nine, U_five_mod_twentyfive, by norm_num, U_seven_mod_fortynine⟩

theorem t2_small_prime_values :
    V 3 = 43641 ∧ V 5 = 602017675 ∧ V 7 = 9595937915389 := by
  norm_num [V, S, Finset.sum_range_succ, Nat.choose]

theorem t2_small_primes {p : ℕ} (hp : p.Prime) (ho : Odd p) (hle : p ≤ 7) :
    (p : ℤ)^2 ∣ V p - (p : ℤ) * jacobiSym (p : ℤ) 15 *
      (3 + 4 * jacobiSym (-6) p) := by
  have hmin := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  obtain ⟨h3, h5, h7⟩ := t2_small_prime_values
  have cases : p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num [h3, h5, h7]

end Q494
