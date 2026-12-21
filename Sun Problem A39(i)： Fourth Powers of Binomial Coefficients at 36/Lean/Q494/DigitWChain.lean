import Q494.DigitWTheta

namespace Q494

theorem digit_theta_subst {R : Type*} [CommRing R] (T V : PowerSeries R)
    (ht : PowerSeries.HasSubst T) :
    T * digitTheta (PowerSeries.subst T V) =
      digitTheta T * PowerSeries.subst T (digitTheta V) := by
  unfold digitTheta
  rw [PowerSeries.derivative_subst R ht, PowerSeries.subst_mul ht, PowerSeries.subst_X ht]
  ac_rfl

end Q494

