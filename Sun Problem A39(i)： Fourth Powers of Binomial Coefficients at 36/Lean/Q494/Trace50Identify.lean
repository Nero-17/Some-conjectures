import Q494.Trace50Field
import Q494.CuspParamFinal
import Q494.SchwarzBridge

namespace Q494
open PowerSeries Trace50Field

set_option maxHeartbeats 2400000 in
theorem trace50_identify {e : PowerSeries ℤ} (a : CuspIntData e)
    (R : PowerSeries ℂ) (hr : coeff 0 R = 0)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (P : Polynomial ℂ)
    (hpoly : (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 = ι (P : PowerSeries ℂ))
    (hdeg : P.natDegree ≤ 4)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ) := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  letI : CharZero L := ⟨by
    intro m n h
    have h' : ι (PowerSeries.C (m : ℂ)) = ι (PowerSeries.C (n : ℂ)) := by
      simpa only [map_natCast] using h
    have hc := congrArg (constantCoeff (R := ℂ)) (inj h')
    simpa using hc⟩
  obtain ⟨hs,hparam⟩ := cusp_complex_param ι d compat l hl a.U (subst a.Q a.B) a.F a.S R
    a.hunit a.hs a.hparam hlog
  refine (schwarz_bridge ι inj d Trace50Field.mul compat l _ hl ht (f a.F) R ?_ hr hs hparam
    (f a.Q) (f a.U) (f a.V) (f a.W) (f a.Y) ?_ ?_ ?_ hlog P hpoly hdeg he hp hm).1
  · unfold f
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, a.f0, map_one]
  · simpa only [f, map_mul, PowerSeries.map_X] using congrArg f a.hq
  · simpa only [map_add, map_mul, map_ofNat, map_pow] using congrArg f a.hu
  · simpa only [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow] using congrArg f a.hv

end Q494
