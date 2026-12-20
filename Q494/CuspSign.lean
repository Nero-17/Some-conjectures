import Q494.CuspCoordinate
import Q494.CuspRatio

namespace Q494
open PowerSeries

variable {S : Type*} [CommRing S]

theorem cusp_ratio_sign {p : ℕ} {Z Cs Fx Fy FT FT3 J R : S}
    (ho : 2 * ((p - 1) / 2) + 1 = p)
    (hx : Fx ^ 2 = J * Fy ^ 2)
    (ht : (p : S) ∣ FT - Fx ^ p)
    (ht3 : (p : S) ∣ FT3 - Fy ^ p)
    (hr : (p : S) ∣ R - J ^ ((p - 1) / 2)) :
    (p : S) ∣ FT * Fy - R * (1 + (p : S) * Z * Cs) * (FT3 * Fx) := by
  let I : Ideal S := Ideal.span {(p : S)}
  let f := Ideal.Quotient.mk I
  have he (a b : S) (h : (p : S) ∣ a - b) : f a = f b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have hz : f (p : S) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hpow : Fx ^ p * Fy = J ^ ((p - 1) / 2) * (Fy ^ p * Fx) := by
    have hi (a : S) : a ^ p = (a ^ 2) ^ ((p - 1) / 2) * a := by
      rw [← pow_mul, ← pow_succ, ho]
    rw [hi Fx, hi Fy, hx, mul_pow]
    ring
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f _ = 0
  rw [map_sub, map_mul, map_mul, map_mul, map_add, map_one, map_mul, map_mul,
    hz, zero_mul, zero_mul, add_zero, mul_one, map_mul, he _ _ ht, he _ _ ht3, he _ _ hr]
  simpa only [map_mul, sub_eq_zero] using congrArg f hpow

theorem cusp_shift_units {p : ℕ} (hp : 0 < p) (Z : PowerSeries (ZMod (p^2))) :
    IsUnit (PowerSeries.mk (franelCoeff (p^2))) ∧
    IsUnit (subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
      (PowerSeries.mk (franelCoeff (p^2)))) := by
  have hf : constantCoeff (PowerSeries.mk (franelCoeff (p^2))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [franelCoeff]
  constructor
  · exact PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  · apply PowerSeries.isUnit_iff_constantCoeff.mpr
    obtain ⟨L, hL⟩ := cusp_subst_tail hp (1 + (p : PowerSeries (ZMod (p^2))) * Z) _ hf
    have h := congrArg constantCoeff hL
    rw [map_sub, map_one, map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul,
      sub_eq_zero] at h
    rw [h]
    exact isUnit_one

end Q494
