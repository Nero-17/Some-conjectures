import Q494.CuspParamInt

namespace Q494
open PowerSeries

theorem eta50_cusp_units {u : PowerSeries ℤ} (a : CuspIntData u) :
    u * subst (X*a.B) a.W = 1 ∧
    (u + 6*X + 25*X^2*subst (X*a.B) a.W) * a.B = 1 ∧
    a.B * subst (X*a.B) a.F =
      a.B * (1 - digitTheta u * subst (X*a.B) a.W) := by
  have hz : constantCoeff (X*a.B) = 0 := by simp
  let g := cuspSubst (X*a.B) hz
  have hq : g a.Q = X := by rw [show g = cuspSubst (X*a.B) hz by rfl, cuspSubst_apply, a.htq]
  have hv : g a.V = u := by
    rw [a.hvq]
    rw [show g = cuspSubst (X*a.B) hz by rfl, cuspSubst_apply]
    exact cusp_param_return a.B a.Q a.q0 a.htq u
  have hb : g (subst a.Q a.B) = a.B :=
    (cuspSubst_apply _ hz _).trans (cusp_param_return a.B a.Q a.q0 a.htq a.B)
  have hw : u * g a.W = 1 := by
    have hh := congrArg g a.hw
    rw [map_mul, hv, map_one] at hh
    exact hh
  have h := congrArg g a.hunit
  simp only [a.hu, map_mul, map_add, map_pow, map_ofNat, hv, hq, hb, map_one] at h
  unfold g at hw h
  rw [cuspSubst_apply] at hw h
  exact ⟨hw,h,by rw [a.hf]⟩

end Q494



