import Q494.DigitTraceRatBase

namespace Q494
open PowerSeries

theorem digit_rat_X (p : ℕ) : DigitRat p X X := by
  intro n _
  rw [coeff_X, coeff_X]
  split
  · simpa using wmRat_nat p 1
  · simpa using wmRat_nat p 0

theorem digit_rat_nat (p k : ℕ) : DigitRat p k k := by
  intro n _
  have h (R : Type) [CommRing R] : (k : PowerSeries R) = C (k : R) :=
    (map_natCast (C : R →+* PowerSeries R) k).symm
  rw [h ℚ, h (ZMod (p^2)), coeff_C, coeff_C]
  split
  · exact wmRat_nat p k
  · simpa using wmRat_nat p 0

theorem digit_rat_D (p : ℕ) : DigitRat p (franelD X) (franelD X) := by
  have hx := digit_rat_X p
  have h1 : DigitRat p 1 1 := by simpa using digit_rat_nat p 1
  have h12 : DigitRat p 12 12 := by simpa using digit_rat_nat p 12
  have h64 : DigitRat p 64 64 := by simpa using digit_rat_nat p 64
  exact (h1.sub (h12.mul hx)).sub (h64.mul hx.sq)

end Q494
