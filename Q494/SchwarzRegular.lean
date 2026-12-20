import Q494.SchwarzMobius
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Q494
open PowerSeries

theorem schwarz_regular {K L : Type*} [Field K] [Field L] [CharZero L]
    (ι : PowerSeries K →+* L) (D : L →+ L)
    (hD : ∀ f, D (ι f) = ι (PowerSeries.derivative K f))
    (Z : PowerSeries K) (hZ : PowerSeries.coeff 1 Z ≠ 0) :
    ∃ B : PowerSeries K, schwarzMob D (ι Z) = ι B ∧ D (ι Z) ≠ 0 := by
  have hu : IsUnit (derivative K Z) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using (isUnit_iff_ne_zero.mpr hZ)
  have htwo : (2 : K) ≠ 0 := by
    intro h
    have he := congrArg (ι.comp (PowerSeries.C : K →+* PowerSeries K)) h
    rw [map_ofNat, map_zero] at he
    exact two_ne_zero he
  have ht : IsUnit (2 : PowerSeries K) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa using (isUnit_iff_ne_zero.mpr htwo)
  obtain ⟨U, hU⟩ := hu.exists_right_inv
  obtain ⟨V, hV⟩ := ht.exists_right_inv
  have hi : ι U = (ι (derivative K Z))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, ← map_mul, hU, map_one]
  have hj : ι V = (2 : L)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have he := congrArg ι hV
    rw [map_mul, map_ofNat, map_one] at he
    rw [mul_comm, he]
  refine ⟨derivative K (derivative K (derivative K Z)) * U -
    3 * (derivative K (derivative K Z) * U)^2 * V, ?_, ?_⟩
  · simp only [schwarzMob, hD, map_sub, map_mul, map_pow, map_ofNat, hi, hj,
      div_eq_mul_inv]
  · rw [hD]
    exact (hu.map ι).ne_zero

end Q494
