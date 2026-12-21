import Q494.CuspRoots

namespace Q494.Modular

open Finset

/-- The integral series in q left after extracting the p-divisible indices. -/
noncomputable def traceExtract (p : ℕ) (a : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff (p * n) a

/-- Substitute q = z^p and extend the coefficients to ℂ. -/
noncomputable def traceAtPower (p : ℕ) (b : PowerSeries ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if p ∣ n then ((PowerSeries.coeff (n / p) b : ℤ) : ℂ) else 0

/-- Multiply the rotation sum of q⁻¹ + a(q) by z before forming the sum.
The polar coefficients vanish, leaving p times an integral series in z^p. -/
theorem traceRotation {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ) :
    (∑ j ∈ range p, (PowerSeries.C ((ζ ^ j)⁻¹) +
      PowerSeries.X * PowerSeries.mk (fun n =>
        ((PowerSeries.coeff n a : ℤ) : ℂ) * (ζ ^ j) ^ n))) =
    PowerSeries.X * ((p : ℂ) • traceAtPower p (traceExtract p a)) := by
  rw [sum_add_distrib, ← map_sum, cusp_root_pole hp hz, map_zero, zero_add,
    ← mul_sum, cusp_root_series hz (fun n => ((PowerSeries.coeff n a : ℤ) : ℂ))]
  simp only [traceAtPower, traceExtract, PowerSeries.coeff_mk]

end Q494.Modular
