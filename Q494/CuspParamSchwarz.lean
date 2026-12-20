import Q494.CuspParam
import Q494.SchwarzBridge

namespace Q494
open PowerSeries

theorem cusp_param_log {K : Type*} [CommRing K]
    (U V F S R : PowerSeries K) (huv : U * V = 1)
    (hlog : digitTheta U = U * digitTheta R)
    (hparam : (V - digitTheta V) * F * S = V) :
    (1 + digitTheta R) * F * S = 1 := by
  have h := congrArg digitTheta huv
  rw [digitTheta_mul, hlog, show digitTheta (1 : PowerSeries K) = 0 by simp [digitTheta]] at h
  have hV : U * (V - digitTheta V) = 1 + digitTheta R := by
    linear_combination (1 + digitTheta R) * huv - h
  rw [← hV, mul_assoc U, mul_assoc U, hparam, huv]

theorem cusp_param_schwarz {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : PowerSeries K →+* L) (d : L →+ L)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l : L) (hl : ι X * d l = 1)
    (U V F S R : PowerSeries K) (huv : U * V = 1)
    (hlog : schwarzEuler U = U * schwarzEuler R)
    (hparam : (V - digitTheta V) * F * S = V) :
    ι F * (ι X * ι S * d (l + ι R)) = 1 := by
  have h := congrArg ι (cusp_param_log U V F S R huv hlog hparam)
  have he : ι (digitTheta R) = ι X * d (ι R) := (compat R).symm
  rw [map_mul, map_mul, map_add, map_one, he] at h
  rw [map_add]
  linear_combination h + ι F * ι S * hl

end Q494
