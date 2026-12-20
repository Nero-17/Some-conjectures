import Mathlib

namespace Q494

set_option maxHeartbeats 1000000 in
theorem schwarz_actual_ring_two (a w b c d : ℂ) (hw : w ≠ 0) (hb : b ≠ 0)
    (ha : (a-16)*(a+4) = 0) :
    (a+w^2)^2*((a+w^2)-16)^2*((a+w^2)+4)^2 *
      (3/2*(2*b^2+2*w*c)^2-(6*b*c+2*w*d)*(2*w*b)) / (2*w*b)^4 =
    (a+w^2)^2*(2*a-12+w^2)^2 *
      (3/2*(2*b^2+2*w*c)^2-(6*b*c+2*w*d)*(2*w*b)) / (16*b^4) := by
  have h : ((a+w^2)-16)*((a+w^2)+4) = w^2*(2*a-12+w^2) := by
    linear_combination ha
  rw [mul_assoc ((a+w^2)^2) (((a+w^2)-16)^2) (((a+w^2)+4)^2),
    ← mul_pow ((a+w^2)-16) ((a+w^2)+4) 2, h]
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem schwarz_actual_ring_four (w b c d : ℂ) (hw : w ≠ 0) (hb : b ≠ 0) :
    (w^4)^2*(w^4-16)^2*(w^4+4)^2 *
      (3/2*(12*w^2*b^2+4*w^3*c)^2-(24*w*b^3+36*w^2*b*c+4*w^3*d)*(4*w^3*b)) /
      (4*w^3*b)^4 =
    (w^4-16)^2*(w^4+4)^2 *
      (3/2*(12*b^2+4*w*c)^2-(24*b^3+36*w*b*c+4*w^2*d)*(4*b)) /
      (256*b^4) := by
  field_simp <;> ring

end Q494
