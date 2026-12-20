import Q494.DigitSeriesDefs
import Q494.DoubleJoin

namespace Q494

noncomputable def digitRed (p : ℕ) :
    PowerSeries (ZMod (p^2)) →+* PowerSeries (ZMod p) :=
  PowerSeries.map (doubleRed p)

theorem digit_red_A (p : ℕ) :
    digitRed p (digitPrefix p (franelCoeff (p^2))) =
      (((franelA p).map (Int.castRingHom (ZMod p))) : PowerSeries (ZMod p)) := by
  ext k
  rw [digitRed, PowerSeries.coeff_map, digitPrefix, PowerSeries.coeff_mk,
    Polynomial.coeff_coe, Polynomial.coeff_map, franelA_coeff]
  by_cases h : k < p <;> simp [h, franelCoeff, franelFourth]

private theorem digit_log_coeff (p k : ℕ) :
    (doubleLog p).coeff k = if k < p then doubleRed p (logCoeff (p^2) k) else 0 := by
  unfold doubleLog
  change (Polynomial.lcoeff (ZMod p) k)
    (∑ j ∈ Finset.range p, Polynomial.monomial j (doubleRed p (logCoeff (p^2) j))) = _
  rw [map_sum]
  change (∑ j ∈ Finset.range p,
    (Polynomial.monomial j (doubleRed p (logCoeff (p^2) j))).coeff k) = _
  simp [Polynomial.coeff_monomial, Finset.mem_range]

theorem digit_red_B (p : ℕ) :
    digitRed p (digitPrefix p (logCoeff (p^2))) =
      ((doubleLog p) : PowerSeries (ZMod p)) := by
  ext k
  rw [digitRed, PowerSeries.coeff_map, digitPrefix, PowerSeries.coeff_mk,
    Polynomial.coeff_coe, digit_log_coeff]
  by_cases h : k < p <;> simp [h]

end Q494
