import Q494.CuspParamLog
import Q494.DigitWChain

namespace Q494
open PowerSeries

theorem trace50_shift {e : PowerSeries ℤ} (a : CuspIntData e) (R : PowerSeries ℂ)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (g : PowerSeries ℂ) :
    schwarzEuler (subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) g) =
      (1 + schwarzEuler R) *
        subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) (schwarzEuler g) := by
  let U := PowerSeries.map (Int.castRingHom ℂ) a.U
  have ht : HasSubst (X * U) := HasSubst.of_constantCoeff_zero (by
    change PowerSeries.constantCoeff (X * U) = 0
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul])
  have hu : X * derivative ℂ U = U * (X * derivative ℂ R) := hlog
  rw [a.hq, map_mul, PowerSeries.map_X]
  change X * derivative ℂ (subst (X * U) g) =
    (1 + X * derivative ℂ R) * subst (X * U) (X * derivative ℂ g)
  rw [PowerSeries.derivative_subst ℂ ht, PowerSeries.subst_mul ht,
    PowerSeries.subst_X ht]
  have hd : X * derivative ℂ (X * U) = (1 + X * derivative ℂ R) * (X * U) := by
    change digitTheta (X * U) = (1 + digitTheta R) * (X * U)
    change digitTheta U = U * digitTheta R at hu
    rw [digitTheta_mul, hu, show digitTheta (X : PowerSeries ℂ) = X by simp [digitTheta]]
    ring
  linear_combination (subst (X * U) (derivative ℂ g)) * hd

theorem trace50_shift_polynomial {e : PowerSeries ℤ} (a : CuspIntData e) (R : PowerSeries ℂ)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (p : Polynomial ℂ) (c : ℂ) :
    schwarzEuler (subst (PowerSeries.map (Int.castRingHom ℂ) a.Q)
      (p.eval₂ PowerSeries.C (PowerSeries.C c + X))) =
      (1 + schwarzEuler R) * subst (PowerSeries.map (Int.castRingHom ℂ) a.Q)
        (schwarzEuler (p.eval₂ PowerSeries.C (PowerSeries.C c + X))) :=
  trace50_shift a R hlog _

end Q494
