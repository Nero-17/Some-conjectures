import Q494.EtaIntegralX
import Q494.CuspParamInt

namespace Q494.Eta.XCert
open PowerSeries

set_option maxHeartbeats 2400000 in
theorem curve50_eta_inverse {e : PowerSeries ℤ} (a : CuspIntData e)
    (he : e * etaB = etaA) : a.B * integralX = 1 := by
  have ht : constantCoeff (X*a.B) = 0 := by simp
  let g := cuspSubst (X*a.B) ht
  have hret (Y : PowerSeries ℤ) : g (subst a.Q Y) = Y := by
    unfold g
    rw [cuspSubst_apply, cusp_param_return a.B a.Q a.q0 a.htq]
  have hq : g a.Q = X := by
    unfold g
    rw [cuspSubst_apply, a.htq]
  have hv : g a.V = e := by rw [a.hvq, hret]
  have hw : e * g a.W = 1 := by
    have hh := congrArg g a.hw
    rw [map_mul, hv, map_one] at hh
    exact hh
  have hw' : etaA * g a.W = etaB := by
    rw [← he, mul_right_comm, hw, one_mul]
  have hU : g a.U = integralX := by
    rw [a.hu, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
      map_ofNat, map_ofNat, hv, hq]
    have cancel (x y : PowerSeries ℤ) (h : x*(etaA*etaB) = y*(etaA*etaB)) : x = y := by
      have k := congrArg (fun z : PowerSeries ℤ => z * (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ)) h
      simpa only [mul_assoc, show (etaA*etaB) * (↑(etaAB_unit.unit⁻¹) : PowerSeries ℤ) = 1 from
        etaAB_unit.unit.val_inv, mul_one] using k
    apply cancel
    rw [integralX_cleared]
    linear_combination etaA * he + 25 * X^2 * etaB * hw'
  have h := congrArg g a.hunit
  rw [map_mul, hret, map_one, hU, mul_comm] at h
  exact h

end Q494.Eta.XCert
