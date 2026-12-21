import Q494.LocalParamLift

noncomputable section
namespace Q494.CurveValue
open Q494.Newton PowerSeries
variable {K D S : Type*} [CommRing K] [CommRing D] [CommRing S]

theorem param_series (q : PowerSeries K →+* D) (hi : Function.Injective q)
    (t F : PowerSeries K) (ht : constantCoeff t = 0)
    {U V : D} (hx : q t * U = 1)
    (hy : q (PowerSeries.subst ((X : PowerSeries K)^3) t) * V = 1)
    (hphi : phi U V = 0)
    (hparam : digitTheta t ^ 2 =
      t^2 * (cuspSubst t ht F)^2 * ((1-16*t)*(1+4*t))) :
    jacDen U V * q (cuspSubst t ht F)^2 =
      9 * jacDen V U * q (cuspSubstThree t ht F)^2 := by
  let d : PowerSeries K →+ D :=
    { toFun := fun f => q (digitTheta f)
      map_zero' := by simp [digitTheta]
      map_add' := by intros; simp only [digitTheta, map_add, mul_add] }
  have hr (a b : PowerSeries K) : d (a*b) = d a * q b + q a * d b := by
    change q (digitTheta (a*b)) = q (digitTheta a) * q b + q a * q (digitTheta b)
    rw [digitTheta_mul, map_add, map_mul, map_mul]
  apply param_localize q hi d hr hx hy hphi
  · change q (digitTheta t)^2 = _
    rw [← map_pow, hparam, one_mul]
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one]
  · let g := cuspSubst ((X : PowerSeries K)^3) (by simp)
    change q (digitTheta (PowerSeries.subst ((X : PowerSeries K)^3) t))^2 = _
    rw [param_theta_three]
    have e := congrArg (q.comp g) hparam
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one,
      RingHom.comp_apply] at e
    have eg (f : PowerSeries K) : PowerSeries.subst ((X : PowerSeries K)^3) f = g f :=
      (cuspSubst_apply _ _ _).symm
    rw [eg, eg]
    change q (3 * g (digitTheta t))^2 =
      9 * q (g t)^2 * q (g (cuspSubst t ht F))^2 * ((1-16*q (g t))*(1+4*q (g t)))
    rw [map_mul, map_ofNat, mul_pow, e]
    ring

theorem param_image (G : S →+* D) (q : PowerSeries K →+* D)
    (hi : Function.Injective q) (t F : PowerSeries K) (ht : constantCoeff t = 0)
    {x y U V J : S} (hx : G x = q t)
    (hy : G y = q (PowerSeries.subst ((X : PowerSeries K)^3) t))
    (hxU : x*U = 1) (hyV : y*V = 1) (hphi : phi U V = 0)
    (hj : J * jacDen U V = 9 * jacDen V U) (hu : IsUnit (jacDen U V))
    (hparam : digitTheta t ^ 2 =
      t^2 * (cuspSubst t ht F)^2 * ((1-16*t)*(1+4*t))) :
    q (cuspSubst t ht F)^2 = G J * q (cuspSubstThree t ht F)^2 := by
  have e := param_series q hi t F ht (U := G U) (V := G V)
    (by rw [← hx, ← map_mul, hxU, map_one])
    (by rw [← hy, ← map_mul, hyV, map_one])
    (by rw [← map_phi, hphi, map_zero]) hparam
  have he := congrArg G hj
  rw [map_mul, map_mul, map_ofNat, jacDen_map, jacDen_map] at he
  apply (hu.map G).mul_left_cancel
  rw [jacDen_map, e, ← he]
  ring

end Q494.CurveValue
