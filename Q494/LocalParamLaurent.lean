import Q494.LocalParamJoin
import Q494.PhiFrob

noncomputable section
namespace Q494.CurveValue
open Q494.Newton Q494.PhiEisenstein PowerSeries
variable {K : Type*} [CommRing K]
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

theorem param_laurent (t F : PowerSeries K) (ht : constantCoeff t = 0)
    {U V : LaurentSeries K} (hu : (t : LaurentSeries K) * U = 1)
    (hv : ((PowerSeries.subst (X^3) t : PowerSeries K) : LaurentSeries K) * V = 1)
    (hphi : phi U V = 0)
    (hparam : digitTheta t ^ 2 =
      t^2 * (cuspSubst t ht F)^2 * ((1-16*t)*(1+4*t))) :
    jacDen U V * (cuspSubst t ht F : LaurentSeries K)^2 =
      9 * jacDen V U * (cuspSubstThree t ht F : LaurentSeries K)^2 := by
  let q := algebraMap (PowerSeries K) (LaurentSeries K)
  have hi : Function.Injective q := by
    intro a b hab
    ext n
    have h := congrArg (fun z : LaurentSeries K => z.coeff (n : ℤ)) hab
    change (a : LaurentSeries K).coeff (n : ℤ) = (b : LaurentSeries K).coeff (n : ℤ) at h
    simpa only [PowerSeries.coeff_coe, Int.natCast_nonneg, not_false_eq_true,
      Int.natAbs_natCast, if_neg (Int.natCast_nonneg n).not_gt] using h
  exact param_series q hi t F ht hu hv hphi hparam

private theorem param_X_inverse :
    ((X : PowerSeries K) : LaurentSeries K) * HahnSeries.single (-1) 1 = 1 := by
  have hX : ((X : PowerSeries K) : LaurentSeries K) = HahnSeries.single 1 1 := by
    ext i
    rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
    by_cases hi : i < 0
    · rw [if_pos hi, if_neg (by omega)]
    · rw [if_neg hi, PowerSeries.coeff_X]
      split <;> split <;> first | rfl | omega
  rw [hX, HahnSeries.single_mul_single]
  simp

theorem param_coordinates (t B : PowerSeries K) (htB : t = X*B)
    (hb : constantCoeff B = 1) :
    ∃ U V : LaurentSeries K, U.coeff (-1) = 1 ∧ (t : LaurentSeries K) * U = 1 ∧
      ((PowerSeries.subst (X^3) t : PowerSeries K) : LaurentSeries K) * V = 1 := by
  have hB : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hb]; exact isUnit_one)
  obtain ⟨C, hc⟩ := hB.exists_right_inv
  have hc0 := congrArg (constantCoeff (R := K)) hc
  rw [map_mul, hb, one_mul, map_one] at hc0
  have hd : (X : PowerSeries K)^1 ∣ C - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    have en : n = 0 := by omega
    rw [en, coeff_zero_eq_constantCoeff_apply, map_sub, hc0, map_one, sub_self]
  rw [pow_one] at hd
  obtain ⟨H, hH⟩ := hd
  let q := algebraMap (PowerSeries K) (LaurentSeries K)
  let U : LaurentSeries K := HahnSeries.single (-1) 1 + q H
  have hU : U.coeff (-1) = 1 := by
    change (HahnSeries.single (-1) 1 + (H : LaurentSeries K)).coeff (-1) = 1
    simp [PowerSeries.coeff_coe]
  have hX : q X * U = q C := by
    have hi : q X * HahnSeries.single (-1) 1 = 1 := param_X_inverse
    unfold U
    rw [mul_add, hi, ← map_mul, ← hH, map_sub, map_one]
    ring
  have hu : (t : LaurentSeries K) * U = 1 := by
    change q t * U = 1
    rw [htB, map_mul, mul_comm (q X), mul_assoc, hX, ← map_mul, hc, map_one]
  refine ⟨U, laurentExpand 3 (by decide) U, hU, hu, ?_⟩
  rw [← expand_substitution 3 (by decide), ← map_mul, hu, map_one]

end Q494.CurveValue
