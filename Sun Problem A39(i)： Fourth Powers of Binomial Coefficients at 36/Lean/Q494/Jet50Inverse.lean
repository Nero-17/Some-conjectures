import Q494.CuspParamInt

namespace Q494
open PowerSeries

theorem jet50_inverse {e : PowerSeries ℤ} (a : CuspIntData e)
    {p : ℕ} (hp : 0 < p) :
    ∃ v : PowerSeries ℤ, v * subst ((X : PowerSeries ℤ)^p) (a.B * subst (X*a.B) a.F) = 1 ∧
      constantCoeff v = 1 := by
  have h0 : constantCoeff (X*a.B) = 0 := by simp
  have hu : constantCoeff (a.B * subst (X*a.B) a.F) = 1 := by
    rw [map_mul, a.b0, one_mul, ← cuspSubst_apply _ h0]
    exact cusp_const_subst _ h0 _ a.f0
  have hx : constantCoeff (X^p : PowerSeries ℤ) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  have ht : constantCoeff (subst ((X : PowerSeries ℤ)^p) (a.B * subst (X*a.B) a.F)) = 1 := by
    rw [← cuspSubst_apply _ hx]
    exact cusp_const_subst _ hx _ hu
  have hunit : IsUnit (subst ((X : PowerSeries ℤ)^p) (a.B * subst (X*a.B) a.F)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [ht]
    exact isUnit_one
  obtain ⟨v,hv⟩ := hunit.exists_right_inv
  refine ⟨v, (mul_comm _ _).trans hv, ?_⟩
  have h := congrArg (constantCoeff (R := ℤ)) hv
  rwa [map_mul, ht, one_mul, map_one] at h

end Q494
