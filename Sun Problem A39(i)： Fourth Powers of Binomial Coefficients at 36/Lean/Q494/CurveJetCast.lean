import Q494.CurveJetTrace
import Q494.PRecurrence
import Q494.DigitWDeriv

namespace Q494.CurveJet
open PowerSeries
variable {K : Type*} [CommRing K]

theorem cast_substitution (a f : PowerSeries ℤ) (ha : constantCoeff a = 0) :
    PowerSeries.map (Int.castRingHom K) (subst a f) =
    subst (PowerSeries.map (Int.castRingHom K) a) (PowerSeries.map (Int.castRingHom K) f) := by
  exact PowerSeries.map_subst (h := Int.castRingHom K)
    (PowerSeries.HasSubst.of_constantCoeff_zero ha) f

theorem franel_cast (m : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod m)) (PowerSeries.mk franelFourth) =
    PowerSeries.mk (franelCoeff m) := by
  ext n
  rw [coeff_map, coeff_mk, coeff_mk]
  simp [franelFourth, franelCoeff]

theorem cast_integral_pair (p : ℕ) (hp : 0 < p) (b u v : PowerSeries ℤ)
    (B : PowerSeries (ZMod (p^2))) (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) b = B)
    (hu : u = b * subst (X*b) (PowerSeries.mk franelFourth))
    (hv : v * subst (X^p) u = 1) :
    PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) ∧
    PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      subst (X^p) (B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2)))) = 1 := by
  have he : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) := by
    rw [hu, map_mul, cast_substitution _ _ (by simp), franel_cast, map_mul, PowerSeries.map_X, hB]
  refine ⟨he, ?_⟩
  have e := congrArg (PowerSeries.map (Int.castRingHom (ZMod (p^2)))) hv
  rw [map_mul, cast_substitution _ _ (by rw [map_pow, constantCoeff_X, zero_pow hp.ne']),
    map_pow, PowerSeries.map_X, he, map_one] at e
  exact e

theorem cast_param (p : ℕ) (b s : PowerSeries ℤ)
    (B S : PowerSeries (ZMod (p^2))) (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) b = B)
    (hS : PowerSeries.map (Int.castRingHom (ZMod (p^2))) s = S)
    (hs : s^2 = (1-16*X)*(1+4*X)) (hs0 : constantCoeff s = 1)
    (hparam : digitTheta (X*b) = X*b * subst (X*b) (PowerSeries.mk franelFourth) * subst (X*b) s) :
    S^2 = (1-16*X)*(1+4*X) ∧ constantCoeff S = 1 ∧
    digitTheta (X*B) = X*B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) *
      subst (X*B) S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS, ← map_pow, hs]
    simp only [map_mul, map_sub, map_one, map_ofNat, map_add, PowerSeries.map_X]
  · rw [← hS, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hs0, map_one]
  · have e := congrArg (PowerSeries.map (Int.castRingHom (ZMod (p^2)))) hparam
    simp only [digit_theta_map, map_mul, cast_substitution (X*b) _ (by simp),
      PowerSeries.map_X, hB, hS, franel_cast] at e
    exact e

end Q494.CurveJet
