import Q494.DoubleJoin

namespace Q494

noncomputable def digitTheta {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative R f

theorem digitTheta_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    digitTheta (f*g) = digitTheta f*g + f*digitTheta g := by
  unfold digitTheta
  rw [(PowerSeries.derivative R).leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem digitTheta_poly (p : ℕ) (f : Polynomial (ZMod p)) :
    digitTheta (f : PowerSeries (ZMod p)) = ((doubleTheta p f) : PowerSeries (ZMod p)) := by
  change PowerSeries.X * PowerSeries.derivative (ZMod p) (f : PowerSeries (ZMod p)) =
    ((Polynomial.X * Polynomial.derivative f : Polynomial (ZMod p)) : PowerSeries (ZMod p))
  rw [PowerSeries.derivative_coe, Polynomial.coe_mul, Polynomial.coe_X]

end Q494
