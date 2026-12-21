import Mathlib

namespace Q494

theorem wm_rho {R : Type*} [CommRing R] (m p F G H J t r L : R)
    (hG : m ∣ G-F*t) (hJ : m ∣ J-(H*t+p*F*r)) (hr : m ∣ 1-r*L*F) :
    m ∣ p*F-(F*J-G*H)*L := by
  rw [show p*F-(F*J-G*H)*L =
    (G-F*t)*(H*L) - (J-(H*t+p*F*r))*(F*L) + (1-r*L*F)*(p*F) by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_left hJ _))
    (dvd_mul_of_dvd_left hr _)

theorem wm_rho_square {R : Type*} [CommRing R] (m F G H J t r L D : R)
    (hG : m ∣ G-F*t) (hJ : m ∣ J-(H*t+1*F*r)) (hr : m ∣ 1-r*L*F)
    (hd : m ∣ D-L^2) : m ∣ F^2-(F*J-G*H)^2*D := by
  have h := wm_rho m 1 F G H J t r L hG hJ hr
  rw [show F^2-(F*J-G*H)^2*D =
    (1*F-(F*J-G*H)*L)*(F+(F*J-G*H)*L) - (D-L^2)*(F*J-G*H)^2 by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hd _)

end Q494
