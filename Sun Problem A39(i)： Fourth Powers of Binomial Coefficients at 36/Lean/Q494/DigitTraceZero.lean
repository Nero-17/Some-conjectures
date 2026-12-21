import Q494.DigitTraceMixed
import Q494.DigitWTheta

namespace Q494
open PowerSeries

theorem digit_euler_zero (F : PowerSeries ℚ) (hf : constantCoeff F = 0)
    (hd : schwarzEuler F = 0) : F = 0 := by
  ext n
  cases n with
  | zero => simpa using hf
  | succ n =>
    have h := schwarzEuler_coeff F (n+1)
    rw [hd, map_zero] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem digit_trace_invariants (F G : PowerSeries ℚ)
    (hF : franelL schwarzEuler X F = 0) (hG : schwarzLogL F G = 0) :
    franelE schwarzEuler X F = 0 ∧ digitMixed F G = 0 := by
  have hz (A : PowerSeries ℚ) : constantCoeff (schwarzEuler A) = 0 := by
    change constantCoeff (X * derivative ℚ A) = 0
    simp
  have hx : schwarzEuler (X : PowerSeries ℚ) = X := by
    change X * derivative ℚ X = X
    simp [PowerSeries.derivative_X]
  have he : franelE schwarzEuler X F = 0 := by
    apply digit_euler_zero
    · simp [franelE, hz]
    · rw [franelE_derivative schwarzEuler (fun a b => digitTheta_mul a b) X F hx,
        hF, mul_zero]
  refine ⟨he, digit_euler_zero _ ?_ ?_⟩
  · simp [digitMixed, hz]
  · rw [digit_mixed_deriv, hG, hF, he]
    ring

end Q494
