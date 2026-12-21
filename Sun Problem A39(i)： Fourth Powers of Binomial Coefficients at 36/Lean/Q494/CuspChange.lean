import Q494.CuspGeneralFrob
import Q494.CuspSubst

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_comp (a b : PowerSeries R) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (F : PowerSeries R) :
    cuspSubst b hb (cuspSubst a ha F) = subst (cuspSubst b hb a) F := by
  rw [cuspSubst_apply, cuspSubst_apply, cuspSubst_apply]
  exact PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha)
    (PowerSeries.HasSubst.of_constantCoeff_zero hb) F

theorem cusp_const_subst (a : PowerSeries R) (ha : constantCoeff a = 0)
    (u : PowerSeries R) (hu : constantCoeff u = 1) :
    constantCoeff (cuspSubst a ha u) = 1 := by
  have hd : (X : PowerSeries R)^1 ∣ u - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    have he : n = 0 := by omega
    rw [he, coeff_zero_eq_constantCoeff_apply, map_sub, hu, map_one, sub_self]
  obtain ⟨g,hg⟩ := hd
  rw [pow_one, sub_eq_iff_eq_add] at hg
  rw [hg, map_add, map_mul, cuspSubst_X, map_one, map_add, map_mul, ha,
    zero_mul, zero_add, map_one]

theorem cusp_coordinate_exists (p : ℕ) [Fact p.Prime]
    (u Q : PowerSeries (ZMod (p^2))) (hu : constantCoeff u = 1)
    (hq : constantCoeff Q = 0) (hqt : subst Q (X * u) = X) (htq : subst (X * u) Q = X) :
    ∃ V Z : PowerSeries (ZMod (p^2)), constantCoeff V = 1 ∧
      V = subst Q u ∧ Q * V = X ∧
      subst (Q ^ p) (X * u) = X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) ∧
      V ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) =
        subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) V := by
  have hp := (Fact.out : p.Prime).pos
  have ht : constantCoeff (X * u) = 0 := by simp
  have hpq : constantCoeff (Q^p) = 0 := by rw [map_pow,hq,zero_pow hp.ne']
  have hpx : constantCoeff ((X : PowerSeries (ZMod (p^2)))^p) = 0 := by
    rw [map_pow,constantCoeff_X,zero_pow hp.ne']
  let V := cuspSubst Q hq u
  have hv : constantCoeff V = 1 := cusp_const_subst Q hq u hu
  have hunit : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hv]; exact isUnit_one)
  have hQV : Q * V = X := by
    rw [← cuspSubst_apply _ hq, map_mul, cuspSubst_X] at hqt
    exact hqt
  obtain ⟨d,hd⟩ := cusp_general_frob p u
  obtain ⟨Z,hZ⟩ := (show V^p ∣ cuspSubst Q hq d from (hunit.pow p).dvd)
  have he : V^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) = subst (Q^p) u := by
    rw [← cuspSubst_apply _ hpx] at hd
    have hh := congrArg (cuspSubst Q hq) hd
    rw [map_sub, cusp_comp, map_pow, cuspSubst_X, map_pow, map_mul, map_natCast, hZ] at hh
    change subst (Q^p) u - V^p = _ at hh
    linear_combination -hh
  have htQ : subst (Q^p) (X*u) = X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) := by
    rw [← cuspSubst_apply _ hpq, map_mul, cuspSubst_X, cuspSubst_apply, ← he,
      ← mul_assoc, ← mul_pow, hQV]
  refine ⟨V,Z,hv,cuspSubst_apply _ _ _,hQV,htQ,?_⟩
  have hback : cuspSubst (X*u) ht V = u := by
    unfold V
    rw [cusp_comp, cuspSubst_apply, htq, ← PowerSeries.map_algebraMap_eq_subst_X]
    ext n
    simp
  rw [he, ← htQ, ← cuspSubst_apply _ hpq (X*u), ← cusp_comp _ _ ht hpq, hback,
    cuspSubst_apply]

end Q494

