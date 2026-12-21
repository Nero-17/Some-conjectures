import Q494.EtaIntegralX

namespace Q494.Eta.XCert
open PowerSeries

private theorem first_mul (f g : PowerSeries ℤ) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  rw [coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem first_euler (m : ℕ) :
    coeff 1 (formalEuler m) = if m = 1 then (-1 : ℤ) else 0 := by
  rw [formalEuler, coeff_mk, finiteEuler, Finset.prod_range_one]
  by_cases h : m = 1
  · subst m
    simp
  · simp [coeff_X_pow, h, Ne.symm h]

theorem eta50_A_first : coeff 1 etaA = -2 := by
  norm_num [etaA, pow_two, first_mul, first_euler, constantCoeff_formalEuler]

theorem eta50_B_first : coeff 1 etaB = 0 := by
  norm_num [etaB, pow_two, first_mul, first_euler, constantCoeff_formalEuler]

end Q494.Eta.XCert
