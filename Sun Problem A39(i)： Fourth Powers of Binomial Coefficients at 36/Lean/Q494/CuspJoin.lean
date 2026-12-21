import Q494.CuspBridge
import Q494.CuspExp
import Q494.DigitSeriesJoin

namespace Q494
open PowerSeries

theorem cusp_franel_dwork (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P V U L M N E Z FT : PowerSeries (ZMod (p^2)))
    (hFT : FT = PowerSeries.subst (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
          (PowerSeries.mk (franelCoeff (p^2))))
    (hu : IsUnit V) (hdeg : ∀ k, p ≤ k → coeff k P = 0)
    (htrace : P * (V ^ p * ((1 + (p : PowerSeries (ZMod (p^2))) * Z) * FT)) =
      PowerSeries.mk (franelCoeff (p^2)) * V ^ p + (p : PowerSeries (ZMod (p^2))) ^ 3 * E)
    (hden : V ^ p * ((1 + (p : PowerSeries (ZMod (p^2))) * Z) * FT) = 1 + X ^ p * L)
    (hexp : V ^ p = (∑ k ∈ Finset.range p,
      (-(p : PowerSeries (ZMod (p^2))) * U) ^ k *
      C ((k.factorial : ZMod (p ^ 2))⁻¹)) + X ^ p * M)
    (hlog : PowerSeries.mk (franelCoeff (p^2)) * U =
      PowerSeries.mk (logCoeff (p^2)) + X ^ p * N) :
    (p : PowerSeries (ZMod (p^2))) *
      (digitPrefix p (franelCoeff (p^2)) * Z - digitPrefix p (logCoeff (p^2))) = 0 ∧
    PowerSeries.mk (franelCoeff (p^2)) =
      digitPrefix p (franelCoeff (p^2)) * FT := by
  rw [cusp_exp_trunc (Fact.out : p.Prime)] at hexp
  have h := cusp_trace_full _ _ (digit_series_sq p) hu hdeg htrace hden hexp hlog
  subst FT
  apply franel_dwork_of_trace p hp Z
  rw [mul_assoc]
  exact h

end Q494

