import Q494.CuspParamInt

namespace Q494
open PowerSeries

theorem trace50_local {e : PowerSeries ℤ} (a : CuspIntData e) (p : ℕ) (hp : 0 < p) :
    ∃ v : PowerSeries ℤ, v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1 := by
  have hx : constantCoeff (X^p : PowerSeries ℤ) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  have ht : constantCoeff (X*a.B) = 0 := by simp
  have hf : constantCoeff (subst (X*a.B) a.F) = 1 := by
    rw [← cuspSubst_apply _ ht]
    exact cusp_const_subst _ ht _ a.f0
  have h : IsUnit (subst (X^p : PowerSeries ℤ) (a.B * subst (X*a.B) a.F)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hb : constantCoeff (a.B * subst (X*a.B) a.F) = 1 := by
      rw [map_mul, a.b0, hf, one_mul]
    rw [← cuspSubst_apply _ hx, cusp_const_subst _ hx _ hb]
    exact isUnit_one
  obtain ⟨w, hw⟩ := h
  exact ⟨↑(w⁻¹), by rw [← hw]; exact w.inv_val⟩

end Q494
