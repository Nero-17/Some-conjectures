import Q494.CuspParamSchwarz
import Q494.SchwarzFinal
import Q494.DigitWDeriv

namespace Q494
open PowerSeries

theorem cusp_complex_param {L : Type*} [Field L] [CharZero L]
    (ι : PowerSeries ℂ →+* L) (d : L →+ L)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l : L) (hl : ι X * d l = 1)
    (U V F S : PowerSeries ℤ) (R : PowerSeries ℂ)
    (huv : U * V = 1) (hs : S ^ 2 = (1 - 16 * X) * (1 + 4 * X))
    (hp : (V - digitTheta V) * F * S = V)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) U) =
      PowerSeries.map (Int.castRingHom ℂ) U * schwarzEuler R) :
    (ι (PowerSeries.map (Int.castRingHom ℂ) S)) ^ 2 = franelD (ι X) ∧
      ι (PowerSeries.map (Int.castRingHom ℂ) F) *
        (ι X * ι (PowerSeries.map (Int.castRingHom ℂ) S) * d (l + ι R)) = 1 := by
  constructor
  · rw [← map_pow, ← map_pow, hs]
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X, franelD]
    ring
  · refine cusp_param_schwarz ι d compat l hl _ (PowerSeries.map (Int.castRingHom ℂ) V)
      _ _ R ?_ hlog ?_
    · rw [← map_mul, huv, map_one]
    · simpa only [map_mul, map_sub, digit_theta_map] using
        congrArg (PowerSeries.map (Int.castRingHom ℂ)) hp

end Q494
