import Q494.T1InertSpecialize
import Q494.CuspFrob
import Q494.DigitSeries
import Q494.CurveJetCast
import Q494.CurveJetInject

namespace Q494.Modular
open PowerSeries

theorem inertFranelFrob (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    PowerSeries.mk (franelCoeff p) =
      inertFranelValue (3*(p-1)/4+1) X * (PowerSeries.mk (franelCoeff p))^p := by
  have hr (n : ℕ) : doubleRed p (franelCoeff (p^2) n) = franelCoeff p n := by
    simp only [franelCoeff, map_sum, map_pow, map_natCast]
  have hm : PowerSeries.map (doubleRed p) (PowerSeries.mk (franelCoeff (p^2))) =
      PowerSeries.mk (franelCoeff p) := by
    ext n
    rw [coeff_map, coeff_mk, coeff_mk, hr]
  have hs : PowerSeries.map (doubleRed p) (digitSparse p (franelCoeff (p^2))) =
      digitSparse p (franelCoeff p) := by
    ext n
    by_cases h : p ∣ n <;> simp [digitSparse, coeff_map, h, hr]
  have ha : PowerSeries.map (doubleRed p) (digitPrefix p (franelCoeff (p^2))) =
      digitPrefix p (franelCoeff p) := by
    ext n
    by_cases h : n < p <;> simp [digitPrefix, coeff_map, h, hr]
  have hz : (p : PowerSeries (ZMod p)) = 0 := by
    rw [← map_natCast (C (R := ZMod p)), ZMod.natCast_self, map_zero]
  have h := congrArg (PowerSeries.map (doubleRed p)) (franel_digit_series p hp)
  simp only [map_add, map_mul, map_natCast, hz, zero_mul, add_zero, hm, ha, hs,
    cusp_sparse_frob] at h
  have he : digitPrefix p (franelCoeff p) =
      inertFranelValue (3*(p-1)/4+1) (X : PowerSeries (ZMod p)) := by
    rw [CurveJet.prefix_sum]
    simpa only [inertFranelValue, franelCoeff, map_sum, map_pow, map_natCast] using
      (inert_truncation p (C (R := ZMod p)) X).symm
  rw [he] at h
  exact h

theorem inertN_congr (p : ℕ) [Fact p.Prime] (hp : 2 < p) (Θ T : PowerSeries ℤ)
    (hΘ : constantCoeff Θ = 1) (hT : constantCoeff T = 0)
    (hF : Θ = PowerSeries.subst T (PowerSeries.mk franelFourth)) :
    ∃ D : PowerSeries ℤ, Θ^(p-1) * inertFranelValue (3*(p-1)/4+1) T =
      1 + (p : PowerSeries ℤ)*D := by
  let f := Int.castRingHom (ZMod p)
  have ht : constantCoeff (PowerSeries.map f T) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hT, map_zero]
  have he : PowerSeries.map f Θ =
      cuspSubst (PowerSeries.map f T) ht (PowerSeries.mk (franelCoeff p)) := by
    unfold f
    rw [hF, CurveJet.cast_substitution _ _ hT, CurveJet.franel_cast, cuspSubst_apply]
  have hv := congrArg (cuspSubst (PowerSeries.map f T) ht) (inertFranelFrob p hp)
  rw [map_mul, map_pow, inertFranelValue_map, cuspSubst_X, ← he] at hv
  have hu : IsUnit (PowerSeries.map f Θ) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hΘ]; exact isUnit_one)).map _
  have hred : PowerSeries.map f (Θ^(p-1) * inertFranelValue (3*(p-1)/4+1) T - 1) = 0 := by
    rw [map_sub, map_mul, map_pow, inertFranelValue_map, map_one, sub_eq_zero]
    apply hu.mul_left_cancel
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), mul_one, mul_comm]
    exact hv.symm
  have hd (n : ℕ) :
      (p : ℤ) ∣ coeff n (Θ^(p-1) * inertFranelValue (3*(p-1)/4+1) T - 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have h := congrArg (coeff n) hred
    rw [coeff_map, map_zero] at h
    exact h
  choose d hd using hd
  refine ⟨PowerSeries.mk d, ?_⟩
  rw [add_comm (1 : PowerSeries ℤ), ← sub_eq_iff_eq_add]
  ext n
  rw [← map_natCast (C (R := ℤ)), coeff_C_mul, coeff_mk, hd]

end Q494.Modular
