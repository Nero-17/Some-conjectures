import Q494.CuspParamInt
import Q494.CuspParamComplex

namespace Q494
open PowerSeries

set_option maxHeartbeats 1800000 in
theorem cusp_param_final {L : Type*} [Field L] [CharZero L]
    {u : PowerSeries ℤ} (a : CuspIntData u)
    (ι : PowerSeries ℂ →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (R : PowerSeries ℂ) (hr : coeff 0 R = 0)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (A B : Polynomial ℂ) (hcop : IsCoprime A B) (hB : B ≠ 0)
    (rat : schwarzMob d (l+ι R) * (ι X * franelD (ι X))^2 *
      B.eval₂ (ι.comp C) (ι X) = A.eval₂ (ι.comp C) (ι X))
    (ordinary : ∀ z : ℂ, z ≠ 0 → z ≠ 1/16 → z ≠ -1/4 →
      SchwarzRationalChart ι A B (ι (C z)+ι X))
    (plus : SchwarzRationalChart ι A B (ι (C (1/16))+(ι X)^2))
    (minus : SchwarzRationalChart ι A B (ι (C (-1/4))+(ι X)^2))
    (infty : SchwarzRationalChart ι A B (((ι X)^4)⁻¹)) :
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ)) ∧
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F * R) = (franelG n : ℂ)) := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  obtain ⟨hs,hp⟩ := cusp_complex_param ι d compat l hl a.U (subst a.Q a.B) a.F a.S R
    a.hunit a.hs a.hparam hlog
  refine schwarz_final ι hi d mul compat l _ hl ht (f a.F) R ?_ hr hs hp
    (f a.Q) (f a.U) (f a.V) (f a.W) (f a.Y) ?_ ?_ ?_ hlog
    A B hcop hB rat ordinary plus minus infty
  · unfold f
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, a.f0, map_one]
  · simpa only [f, map_mul, PowerSeries.map_X] using congrArg f a.hq
  · simpa only [map_add, map_mul, map_ofNat, map_pow] using congrArg f a.hu
  · simpa only [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow] using congrArg f a.hv

end Q494
