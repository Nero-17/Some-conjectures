import Q494.DigitTraceRatBase

namespace Q494

theorem digit_rat_F (p : ℕ) :
    DigitRat p (PowerSeries.mk fun n => (franelFourth n : ℚ))
      (PowerSeries.mk (franelCoeff (p^2))) := by
  intro n _
  simp only [PowerSeries.coeff_mk, franelFourth, franelCoeff, Int.cast_sum,
    Int.cast_pow, Int.cast_natCast]
  apply wmRat.sum
  intro j _
  exact (wmRat_nat p (n.choose j)).pow 4

theorem digit_rat_G (p : ℕ) [Fact p.Prime] :
    DigitRat p (PowerSeries.mk franelG) (PowerSeries.mk (logCoeff (p^2))) := by
  intro n hn
  simp only [PowerSeries.coeff_mk]
  exact wm_log_cast hn

end Q494
