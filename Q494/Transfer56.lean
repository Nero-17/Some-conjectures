import Q494.Trace50Transfer
import Q494.Trace50Pull
import Q494.Trace50Identify
import Q494.Transfer56Poly

namespace Q494
open PowerSeries Trace50Field

set_option maxHeartbeats 1800000 in
theorem transfer56_identify {e : PowerSeries ℤ} (a : CuspIntData e)
    (R : PowerSeries ℂ) (hr : coeff 0 R = 0)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (H Iseries J K t : PowerSeries ℂ) (P : Polynomial ℂ)
    (hH : subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) H =
      PowerSeries.map (Int.castRingHom ℂ) a.U)
    (ht : subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) t = X)
    (hi : schwarzEuler H = Iseries + H)
    (hj : schwarzEuler Iseries = J + Iseries)
    (hk : schwarzEuler J = K + J)
    (h : 2 * H^2 * P.eval₂ C t * Iseries^4 =
      (H - 16*X)^2 * (H + 4*X)^2 * (3*J^2 - 2*K*Iseries))
    (hdeg : P.natDegree ≤ 4)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ) := by
  refine trace50_identify a R hr hlog P ?_ hdeg he hp hm
  refine trace50_transfer a R H Iseries J K (P : PowerSeries ℂ) hlog hi hj hk
    ⟨hH, (trace50_pull a).2.2, ?_⟩
  let q := PowerSeries.map (Int.castRingHom ℂ) a.Q
  have hq : constantCoeff q = 0 := by
    unfold q
    rw [a.hq, map_mul, PowerSeries.map_X, map_mul, constantCoeff_X, zero_mul]
  have h' := congrArg (cuspSubst q hq) h
  have hH' := (cuspSubst_apply q hq H).trans hH
  simp only [map_mul, map_pow, map_ofNat, map_add, map_sub, hH', cuspSubst_X,
    transfer56_poly q t hq ht P] at h'
  simp only [cuspSubst_apply] at h'
  exact h'

end Q494



