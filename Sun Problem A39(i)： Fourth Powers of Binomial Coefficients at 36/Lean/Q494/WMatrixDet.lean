import Mathlib

namespace Q494

theorem wm_det {R : Type*} [CommRing R] (m p A B C E F G H J U V S T : R)
    (h1 : m ∣ F - (A*U + p*B*S)) (h2 : m ∣ G - (A*V + p*B*T))
    (h3 : m ∣ H - (C*U + p*E*S)) (h4 : m ∣ J - (C*V + p*E*T)) :
    m ∣ (F*J-G*H) - p*(A*E-B*C)*(U*T-V*S) := by
  convert dvd_sub
    (dvd_add (dvd_mul_of_dvd_left h1 J) (dvd_mul_of_dvd_right h4 (A*U + p*B*S)))
    (dvd_add (dvd_mul_of_dvd_left h2 H) (dvd_mul_of_dvd_right h3 (A*V + p*B*T)))
    using 1
  <;> ring

end Q494
