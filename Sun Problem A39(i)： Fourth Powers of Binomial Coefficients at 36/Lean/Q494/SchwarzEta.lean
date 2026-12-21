import Q494.SchwarzOrdinary

namespace Q494
open PowerSeries

theorem schwarz_eta_coeff {F : Type*} [Field F] [CharZero F]
    (q U V W Y R : PowerSeries F) (hq : q = X * U)
    (hu : U = V + 6*q + 25*q^2*W) (hv : V = 1 - 2*q + q^2*Y)
    (hr : schwarzEuler U = U * schwarzEuler R) : coeff 1 R = 4 := by
  have hzero : constantCoeff q = 0 := by rw [hq, map_mul]; simp
  have hu0 : constantCoeff U = 1 := by
    rw [hu, hv]
    simp [map_ofNat, hzero]
  have hu0' : coeff 0 U = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hu0]
  have hq1 : coeff 1 q = 1 := by rw [hq, schwarz_X_coeff, hu0']
  have tail (A : PowerSeries F) : coeff 1 (q^2*A) = 0 := by
    rw [pow_two, mul_assoc, hq, mul_assoc, schwarz_X_coeff,
      coeff_zero_eq_constantCoeff_apply]
    simp
  have hu1 : coeff 1 U = 4 := by
    have h2 : (2 : PowerSeries F) = C 2 := by rw [map_ofNat]
    have h6 : (6 : PowerSeries F) = C 6 := by rw [map_ofNat]
    have h25 : (25 : PowerSeries F) = C 25 := by rw [map_ofNat]
    rw [hu, hv, mul_assoc (25 : PowerSeries F), h2, h6, h25]
    simp only [map_add, map_sub, coeff_C_mul, hq1, tail]
    norm_num [coeff_one]
  have hd : coeff 0 (derivative F R) = coeff 1 R := by
    have e := schwarzEuler_coeff R 1
    change coeff 1 (X * derivative F R) = _ at e
    rw [schwarz_X_coeff, Nat.cast_one, one_mul] at e
    exact e
  have e := congrArg (coeff 1) hr
  rw [schwarzEuler_coeff, Nat.cast_one, one_mul, hu1] at e
  change 4 = coeff 1 (U * (X * derivative F R)) at e
  rw [mul_left_comm, schwarz_X_coeff, coeff_zero_eq_constantCoeff_apply,
    map_mul, hu0, one_mul, ← coeff_zero_eq_constantCoeff_apply, hd] at e
  exact e.symm

end Q494
