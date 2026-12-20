import Q494.DigitWTheta

namespace Q494
open PowerSeries

theorem digit_log_of_wr {R : Type*} [CommRing R] (p : ℕ) (F G S V : PowerSeries R)
    (hf : constantCoeff F = 1) (hs : constantCoeff S = 1)
    (hv : (V - digitTheta V)*F*S = V)
    (hw : X^p ∣ (F^2 + F * digitTheta G - G * digitTheta F)*S - F) :
    X^p ∣ F^2 * digitTheta V + V*(F*digitTheta G-G*digitTheta F) := by
  have hu : IsUnit (F*S) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_mul, hf, hs, one_mul]
    exact isUnit_one)
  obtain ⟨U, hU⟩ := hu.exists_right_inv
  obtain ⟨W, hW⟩ := hw
  refine ⟨V*F*W*U, ?_⟩
  calc
    _ = (F^2 * digitTheta V + V*(F*digitTheta G-G*digitTheta F)) * (F*S) * U := by
      rw [mul_assoc _ (F*S) U, hU, mul_one]
    _ = V*F*(X^p*W)*U := by
      rw [← hW]
      linear_combination -F^2 * U * hv
    _ = _ := by ring

end Q494
