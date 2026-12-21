import Q494.DigitSeries
import Q494.DigitSeriesUnit
import Q494.DigitSeriesTaylor
import Q494.T2Dwork

namespace Q494

open PowerSeries

theorem franel_dwork_of_trace (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (Z : PowerSeries (ZMod (p^2)))
    (htrace :
      (digitPrefix p (franelCoeff (p^2)) -
        (p : PowerSeries (ZMod (p^2))) * digitPrefix p (logCoeff (p^2))) *
        (1 + (p : PowerSeries (ZMod (p^2))) * Z) *
        PowerSeries.subst (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
          (PowerSeries.mk (franelCoeff (p^2))) =
        PowerSeries.mk (franelCoeff (p^2))) :
    (p : PowerSeries (ZMod (p^2))) *
      (digitPrefix p (franelCoeff (p^2)) * Z - digitPrefix p (logCoeff (p^2))) = 0 ∧
    PowerSeries.mk (franelCoeff (p^2)) =
      digitPrefix p (franelCoeff (p^2)) *
        PowerSeries.subst (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
          (PowerSeries.mk (franelCoeff (p^2))) := by
  exact dwork_of_digit_trace (digit_series_sq p) (franel_digit_series p hp) htrace
    (digit_series_taylor p (by omega) (franelCoeff (p^2)) _ Z (digit_series_sq p))
    (digit_series_unit p (franelCoeff (p^2)) (by simp [franelCoeff]))

end Q494
