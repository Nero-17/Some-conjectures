import Mathlib.RingTheory.PowerSeries.Substitution

namespace Q494

open PowerSeries
variable {R : Type*} [CommRing R]

noncomputable def cuspSubst (t : PowerSeries R) (ht : constantCoeff t = 0) :
    PowerSeries R →+* PowerSeries R :=
  (PowerSeries.substAlgHom (R := R) (PowerSeries.HasSubst.of_constantCoeff_zero ht)).toRingHom

theorem cuspSubst_apply (t : PowerSeries R) (ht : constantCoeff t = 0) (f : PowerSeries R) :
    cuspSubst t ht f = PowerSeries.subst t f :=
  congrFun (PowerSeries.coe_substAlgHom (R := R)
    (PowerSeries.HasSubst.of_constantCoeff_zero ht)) f

@[simp] theorem cuspSubst_X (t : PowerSeries R) (ht : constantCoeff t = 0) :
    cuspSubst t ht X = t := by
  rw [cuspSubst_apply, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero ht)]

noncomputable def cuspSubstThree (t : PowerSeries R) (ht : constantCoeff t = 0) :
    PowerSeries R →+* PowerSeries R :=
  (cuspSubst ((X : PowerSeries R) ^ 3) (by simp)).comp (cuspSubst t ht)

@[simp] theorem cuspSubstThree_X (t : PowerSeries R) (ht : constantCoeff t = 0) :
    cuspSubstThree t ht X = PowerSeries.subst ((X : PowerSeries R) ^ 3) t := by
  rw [cuspSubstThree, RingHom.comp_apply, cuspSubst_X, cuspSubst_apply]

theorem cuspSubstThree_apply (t : PowerSeries R) (ht : constantCoeff t = 0)
    (f : PowerSeries R) :
    cuspSubstThree t ht f =
      PowerSeries.subst (PowerSeries.subst ((X : PowerSeries R) ^ 3) t) f := by
  rw [cuspSubstThree, RingHom.comp_apply, cuspSubst_apply, cuspSubst_apply]
  exact PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ht)
    (PowerSeries.HasSubst.of_constantCoeff_zero (by change PowerSeries.constantCoeff ((X : PowerSeries R)^3) = 0; simp)) f

end Q494

