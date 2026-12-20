import Q494.CuspParamInt
import Q494.SchwarzLog

namespace Q494
open PowerSeries

theorem cusp_param_log_exists {u : PowerSeries ℤ} (a : CuspIntData u) :
    ∃ R : PowerSeries ℂ, coeff 0 R = 0 ∧
      schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
        PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  let G := f (subst a.Q a.B) * schwarzEuler (f a.U)
  let R := PowerSeries.mk (fun n : ℕ => coeff n G / (n : ℂ))
  have he : schwarzEuler R = G := by
    ext n
    rw [schwarzEuler_coeff]
    by_cases hn : n = 0
    · subst n
      have hz : constantCoeff (schwarzEuler (f a.U)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, schwarzEuler_coeff, Nat.cast_zero, zero_mul]
      rw [Nat.cast_zero, zero_mul, coeff_zero_eq_constantCoeff_apply G]
      unfold G
      rw [map_mul, hz, mul_zero]
    · have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      unfold R
      rw [coeff_mk]
      field_simp
  refine ⟨R, by simp [R], ?_⟩
  change schwarzEuler (f a.U) = f a.U * schwarzEuler R
  rw [he]
  unfold G
  rw [← mul_assoc, ← map_mul, a.hunit, map_one, one_mul]

end Q494
