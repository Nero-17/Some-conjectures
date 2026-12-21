import Q494.Curve50Eta

namespace Q494.Modular
open PowerSeries

theorem eta56_return {e : PowerSeries ℤ} (a : CuspIntData e) :
    e * subst (X*a.B) a.W = 1 := by
  have ht : constantCoeff (X*a.B) = 0 := by simp
  let g := cuspSubst (X*a.B) ht
  have hv : g a.V = e := by
    unfold g
    rw [a.hvq, cuspSubst_apply, cusp_param_return a.B a.Q a.q0 a.htq]
  have hh := congrArg g a.hw
  rw [map_mul, hv, map_one] at hh
  unfold g at hh
  rw [cuspSubst_apply] at hh
  exact hh

end Q494.Modular
