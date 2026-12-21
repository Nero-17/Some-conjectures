import Mathlib

namespace Q494

theorem cusp_eta_square {R : Type*} [CommRing R] (q U W B : R)
    (hu : U * W = 1) (hb : (U + 6 * q + 25 * q ^ 2 * W) * B = 1) :
    ((U - 25 * q ^ 2 * W) * B) ^ 2 = (1 - 16 * (q * B)) * (1 + 4 * (q * B)) := by
  rw [← hb]
  linear_combination -100 * q ^ 2 * B ^ 2 * hu

end Q494
