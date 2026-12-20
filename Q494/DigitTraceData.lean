import Q494.CuspData

namespace Q494.CurveJet
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem digit_trace_data (p : ℕ) [Fact p.Prime] (hp : 2 < p) (d : CuspData p)
    (n : ℕ) (hn : n < p) :
    PowerSeries.coeff n d.P = franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n := by
  have hf : constantCoeff (PowerSeries.mk (franelCoeff (p^2))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [franelCoeff]
  have fu : IsUnit (PowerSeries.mk (franelCoeff (p^2))) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  have vu : IsUnit d.V :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [d.hv]; exact isUnit_one)
  obtain ⟨U, hU⟩ := (show PowerSeries.mk (franelCoeff (p^2)) ∣
    PowerSeries.mk (logCoeff (p^2)) from fu.dvd)
  obtain ⟨L, hL⟩ := cusp_denominator (p := p) (by omega) _ _ _ d.hv hf d.hV
  have ht := cusp_trace_clear (digit_series_sq p) vu d.htrace
  have he := d.hexp U hU.symm
  rw [cusp_exp_trunc (Fact.out : p.Prime)] at he
  have hP := cusp_trace_prefix (r := (p : ZMod (p^2))) (N := 0) (U := U) (M := d.M)
    (franelCoeff (p^2)) (logCoeff (p^2)) d.hdeg ht hL
    (by rw [map_natCast]; exact he) (by rw [mul_zero, add_zero]; exact hU.symm)
  rw [hP, map_sub, coeff_C_mul]
  simp [digitPrefix, hn]

end Q494.CurveJet
