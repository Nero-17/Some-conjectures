import Q494.Curve50Eta

namespace Q494.Eta.XCert
open PowerSeries

theorem transfer56_shape {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA) :
    subst (PowerSeries.map (Int.castRingHom ℂ) a.Q)
      (PowerSeries.map (Int.castRingHom ℂ) integralX) =
        PowerSeries.map (Int.castRingHom ℂ) a.U := by
  have hi := congrArg (cuspSubst a.Q a.q0) (curve50_eta_inverse a he)
  rw [map_mul, map_one, cuspSubst_apply, cuspSubst_apply] at hi
  have hu : subst a.Q integralX = a.U := by
    calc
      _ = (a.U * subst a.Q a.B) * subst a.Q integralX := by rw [a.hunit, one_mul]
      _ = a.U := by rw [mul_assoc, hi, mul_one]
  exact (PowerSeries.map_subst (h := Int.castRingHom ℂ)
    (PowerSeries.HasSubst.of_constantCoeff_zero a.q0) integralX).symm.trans
      (congrArg (PowerSeries.map (Int.castRingHom ℂ)) hu)

end Q494.Eta.XCert
