import Q494.DigitTraceZero
import Q494.DigitTraceODE

namespace Q494
open PowerSeries

private theorem digit_ratio_one (F Y : PowerSeries ℚ)
    (hf : constantCoeff F = 1) (hy : constantCoeff Y = 1)
    (h : F * schwarzEuler Y = 2 * Y * schwarzEuler F) : Y = F^2 := by
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  obtain ⟨U,he⟩ := (show F^2 ∣ Y from (hu.pow 2).dvd)
  subst Y
  rw [map_mul,map_pow,hf,one_pow,one_mul] at hy
  have hm (a b : PowerSeries ℚ) : schwarzEuler (a*b) =
      schwarzEuler a*b + a*schwarzEuler b := digitTheta_mul a b
  have hone : schwarzEuler (1 : PowerSeries ℚ) = 0 := by
    change digitTheta (1 : PowerSeries ℚ) = _
    simp [digitTheta]
  have hd : U-1 = 0 := by
    apply digit_euler_zero
    · rw [map_sub,hy,map_one,sub_self]
    rw [map_sub,hone,sub_zero]
    apply (hu.pow 3).mul_left_cancel
    rw [pow_two,hm,hm] at h
    linear_combination h
  rw [sub_eq_zero.mp hd,mul_one]

set_option maxHeartbeats 1600000 in
theorem digit_trace_identity (F G : PowerSeries ℚ)
    (hf : constantCoeff F = 1)
    (hF : franelL schwarzEuler X F = 0) (hG : schwarzLogL F G = 0) :
    (F^2 + F*digitTheta G - G*digitTheta F)^2 * franelD X = F^2 := by
  obtain ⟨he,hm⟩ := digit_trace_invariants F G hF hG
  let W := F^2 + F*schwarzEuler G - G*schwarzEuler F
  have mul (a b : PowerSeries ℚ) : schwarzEuler (a*b) =
      schwarzEuler a*b + a*schwarzEuler b := digitTheta_mul a b
  have h : 2*franelD X*(F*schwarzEuler W - W*schwarzEuler F) +
      schwarzEuler (franelD X)*F*W = 0 := by
    unfold W
    rw [map_sub,map_add,pow_two F,mul F F,mul F (schwarzEuler G),mul G (schwarzEuler F)]
    unfold digitMixed at hm
    unfold franelE at he
    linear_combination F*hm - 2*G*he
  change W^2 * franelD X = F^2
  apply digit_ratio_one F _ hf
  · have hz (A : PowerSeries ℚ) : constantCoeff (schwarzEuler A) = 0 := by
      change constantCoeff (X * derivative ℚ A) = 0
      simp
    simp [W,franelD,hf,hz]
  · rw [pow_two W,mul (W*W) _,mul W W]
    linear_combination W*h

theorem digit_trace_Q :
    let F := PowerSeries.mk fun n => (franelFourth n : ℚ)
    let G := PowerSeries.mk franelG
    (F^2 + F*digitTheta G - G*digitTheta F)^2 * franelD X = F^2 := by
  obtain ⟨hf,hg⟩ := digit_trace_ode
  apply digit_trace_identity _ _ _ hf hg
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, franelFourth_initial.1, Int.cast_one]

end Q494
