import Q494.SchwarzOrdinary

namespace Q494
open PowerSeries
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def schwarzH (R : PowerSeries F) := 1 + schwarzEuler R
def schwarzJ (R : PowerSeries F) := schwarzEuler (schwarzH R) - schwarzH R
def schwarzK (R : PowerSeries F) := schwarzEuler (schwarzJ R) - 2 * schwarzJ R

private theorem cusp_mul_zero (A B : PowerSeries F) :
    coeff 0 (A*B) = coeff 0 A * coeff 0 B := by
  simp [coeff_mul]

private theorem cusp_mul_one (A B : PowerSeries F) :
    coeff 1 (A*B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by
  rw [coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} by decide]
  simp

set_option maxHeartbeats 800000 in
theorem schwarz_cusp_coeff (R N : PowerSeries F) (hr : coeff 1 R = 4)
    (he : N * (schwarzH R)^2 = (franelD X)^2 *
      (schwarzK R * schwarzH R - C (3/2 : F) * (schwarzJ R)^2)) :
    coeff 0 N = 1/2 ∧ coeff 1 N = 4-12 := by
  have h2 : (2 : PowerSeries F) = C 2 := by rw [map_ofNat]
  have h12 : (12 : PowerSeries F) = C 12 := by rw [map_ofNat]
  have h64 : (64 : PowerSeries F) = C 64 := by rw [map_ofNat]
  have e0 := congrArg (coeff 0) he
  have e1 := congrArg (coeff 1) he
  simp only [pow_two, franelD, schwarzK, schwarzJ, schwarzH, h2, h12, h64,
    map_sub, map_add, coeff_C_mul, cusp_mul_zero, cusp_mul_one, schwarzEuler_coeff,
    hr, Nat.cast_zero, Nat.cast_one] at e0 e1
  norm_num [coeff_one, coeff_X] at e0 e1
  rw [coeff_zero_eq_constantCoeff_apply]
  refine ⟨e0, ?_⟩
  rw [e0] at e1
  linear_combination e1

end
end Q494
