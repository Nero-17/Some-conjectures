import Mathlib

namespace Q494

theorem wm_square {R : Type*} [CommRing R] (m A W F U K L D S : R)
    (h1 : m ∣ F-A*U) (h2 : m ∣ F-W*K*L) (h3 : m ∣ U^2-K^2*S)
    (h4 : m ∣ D-L^2) : m ∣ (W^2*D-A^2*S)*U^2 := by
  have he : (W^2*D-A^2*S)*U^2 =
      ((F-A*U)-(F-W*K*L))*((W*K*L+A*U)*S) +
      (U^2-K^2*S)*(W^2*L^2) + (D-L^2)*(W^2*U^2) := by ring
  rw [he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_sub h1 h2) _)
    (dvd_mul_of_dvd_left h3 _)) (dvd_mul_of_dvd_left h4 _)

end Q494
