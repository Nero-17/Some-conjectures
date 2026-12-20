import Q494.SchwarzLog

namespace Q494
open PowerSeries

set_option maxHeartbeats 2500000 in
theorem digit_trace_ode :
    let F := PowerSeries.mk fun n => (franelFourth n : ℚ)
    let G := PowerSeries.mk franelG
    franelL schwarzEuler PowerSeries.X F = 0 ∧ schwarzLogL F G = 0 := by
  dsimp only
  unfold schwarzLogL franelL
  simp only [mul_assoc (2 : PowerSeries ℚ) X, mul_assoc (4 : PowerSeries ℚ) (X^2)]
  simp only [pow_two (X : PowerSeries ℚ), mul_assoc (X : PowerSeries ℚ) X]
  have h2 : (2 : PowerSeries ℚ) = C 2 := by rw [map_ofNat]
  have h3 : (3 : PowerSeries ℚ) = C 3 := by rw [map_ofNat]
  have h4 : (4 : PowerSeries ℚ) = C 4 := by rw [map_ofNat]
  have h5 : (5 : PowerSeries ℚ) = C 5 := by rw [map_ofNat]
  have h6 : (6 : PowerSeries ℚ) = C 6 := by rw [map_ofNat]
  have h9 : (9 : PowerSeries ℚ) = C 9 := by rw [map_ofNat]
  have h15 : (15 : PowerSeries ℚ) = C 15 := by rw [map_ofNat]
  have h16 : (16 : PowerSeries ℚ) = C 16 := by rw [map_ofNat]
  have h18 : (18 : PowerSeries ℚ) = C 18 := by rw [map_ofNat]
  have h47 : (47 : PowerSeries ℚ) = C 47 := by rw [map_ofNat]
  have h48 : (48 : PowerSeries ℚ) = C 48 := by rw [map_ofNat]
  have h96 : (96 : PowerSeries ℚ) = C 96 := by rw [map_ofNat]
  constructor <;> apply PowerSeries.ext <;> intro k
  all_goals
    rcases k with _ | _ | n
    all_goals
      simp only [h2, h3, h4, h5, h6, h9, h15, h16, h18, h47, h48, h96,
        map_add, map_sub, map_zero, coeff_C_mul, schwarz_X_coeff, schwarz_X_zero,
        schwarzEuler_coeff, Nat.cast_zero, Nat.cast_one, Nat.cast_succ, Nat.cast_add, Nat.cast_ofNat,
        coeff_mk]
  · ring
  · norm_num [franelFourth_initial.1, franelFourth_initial.2]
  · have r := congrArg (fun z : ℤ => (z : ℚ)) (franelFourth_recurrence n)
    push_cast at r
    linear_combination r
  · ring
  · norm_num [franelFourth_initial.1, franelFourth_initial.2, franelG_initial.1,
      franelG_initial.2]
  · linear_combination franelG_recurrence n

end Q494

