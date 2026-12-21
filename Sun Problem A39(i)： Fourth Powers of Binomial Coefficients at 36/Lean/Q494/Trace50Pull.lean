import Q494.CuspParamInt

namespace Q494
open PowerSeries

theorem trace50_pull {e : PowerSeries ℤ} (a : CuspIntData e) :
    let f := PowerSeries.map (Int.castRingHom ℂ)
    let H := f e + 6*X + 25*X^2*subst (X*f a.B) (f a.W)
    subst (f a.Q) H = f a.U ∧ subst (f a.Q) (X*f a.B) = X ∧ f a.U ≠ 0 := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  have ht : constantCoeff (X*a.B) = 0 := by simp
  have hw : subst a.Q (subst (X*a.B) a.W) = a.W := by
    rw [← cuspSubst_apply _ a.q0, ← cuspSubst_apply _ ht, cusp_comp,
      cuspSubst_apply, a.hqt, ← map_algebraMap_eq_subst_X]
    ext n
    simp
  have hu : subst a.Q (e + 6*X + 25*X^2*subst (X*a.B) a.W) = a.U := by
    rw [← cuspSubst_apply _ a.q0, map_add, map_add, map_mul, map_mul, map_mul,
      map_pow, map_ofNat, map_ofNat, cuspSubst_X, cuspSubst_apply, cuspSubst_apply,
      hw, ← a.hvq, ← a.hu]
  have hs (t : PowerSeries ℤ) (h : constantCoeff t = 0) (v : PowerSeries ℤ) :
      f (subst t v) = subst (f t) (f v) :=
    PowerSeries.map_subst (h := Int.castRingHom ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero h) v
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg f hu
    rw [hs _ a.q0, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
      map_ofNat, map_ofNat, hs _ ht, map_mul] at h
    simpa only [f, PowerSeries.map_X] using h
  · have h := congrArg f a.hqt
    rw [hs _ a.q0, map_mul] at h
    simpa only [f, PowerSeries.map_X] using h
  · have h := congrArg f a.hunit
    rw [map_mul, map_one] at h
    intro hz
    change f a.U = 0 at hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h

end Q494
