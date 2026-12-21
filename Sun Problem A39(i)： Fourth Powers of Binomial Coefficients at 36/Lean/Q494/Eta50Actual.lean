import Q494.Eta50First
import Q494.CuspParamInt

namespace Q494.Eta.XCert
open PowerSeries

theorem eta50_actual :
    ∃ e : PowerSeries ℤ, e * etaB = etaA ∧ Nonempty (CuspIntData e) := by
  have hb : IsUnit etaB := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [etaB_const])
  obtain ⟨v,hv⟩ := hb.exists_right_inv
  let e := etaA * v
  have he : e * etaB = etaA := by
    unfold e
    rw [mul_assoc, mul_comm v etaB, hv, mul_one]
  have h0 : constantCoeff e = 1 := by
    have h := congrArg (constantCoeff (R := ℤ)) he
    simpa only [map_mul, etaA_const, etaB_const, mul_one] using h
  have h1 : coeff 1 e = -2 := by
    have h := congrArg (coeff (R := ℤ) 1) he
    rw [coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} by decide] at h
    simpa [coeff_zero_eq_constantCoeff_apply, etaB_const, eta50_B_first, eta50_A_first] using h
  have hd : X^2 ∣ e - (1 - 2*X) := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    interval_cases n
    · simp [coeff_zero_eq_constantCoeff_apply,h0]
    · simp [two_mul, h1, coeff_X]
  obtain ⟨y,hy⟩ := hd
  exact ⟨e, he, cusp_int_data e y (by rw [← hy]; ring)⟩

end Q494.Eta.XCert
