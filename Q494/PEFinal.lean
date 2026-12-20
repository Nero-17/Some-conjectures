import Q494.PBridge
import Q494.PDegree
import Q494.PTop

namespace Q494
open Polynomial

theorem franelEA_derivative_dvd (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p : ℤ)^2 ∣ (k : ℤ)*(franelE franelEuler X (franelA p)).coeff k := by
  rw [franelEA_derivative, coeff_mul]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (franelLA_dvd p hp i.2) _

theorem franelEA_mid (p : ℕ) (hp : p.Prime) :
    (p : ℤ)^3 ∣ (p : ℤ)*(franelE franelEuler X (franelA p)).coeff p := by
  rw [franelEA_derivative, coeff_mul]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  have hs : i.1 + i.2 = p := Finset.mem_antidiagonal.mp hi
  rw [franelLA_coeff p hp i.2, if_neg (show i.2 ≠ p+1 by omega)]
  split
  · exact ⟨-franelFourth p, by ring⟩
  exact dvd_zero _

theorem franelEA_dvd (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p : ℤ)^2 ∣ (franelE franelEuler X (franelA p)).coeff k := by
  exact franelE_coeff_dvd p hp (franelE franelEuler X (franelA p)).coeff
    (franelEA_zero p)
    (fun _ h => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (franelEA_degree p hp) h))
    (franelEA_derivative_dvd p hp) (franelEA_mid p hp)
    (franelFourth (p-1)) (-4*(16*(p : ℤ)^2-1))
    (franelFourth_pred_dvd p hp) (franelEA_top_eq p hp) k

end Q494
