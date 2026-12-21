import Q494.SchwarzLog
import Q494.DigitWTheta

namespace Q494
open PowerSeries

noncomputable def digitMixed (F G : PowerSeries ℚ) :=
  2*franelD X*(F*(schwarzEuler (schwarzEuler G)+2*schwarzEuler F)+
    G*schwarzEuler (schwarzEuler F)-schwarzEuler F*(schwarzEuler G+F))+
    schwarzEuler (franelD X)*(F*(schwarzEuler G+F)+G*schwarzEuler F)-
    8*(X+15*X^2)*F*G

set_option maxHeartbeats 1600000 in
theorem digit_mixed_deriv (F G : PowerSeries ℚ) :
    schwarzEuler (digitMixed F G) = 2*F*schwarzLogL F G +
      2*G*franelL schwarzEuler X F - 2*franelE schwarzEuler X F := by
  have mul (x y : PowerSeries ℚ) :
      schwarzEuler (x*y) = schwarzEuler x*y + x*schwarzEuler y :=
    digitTheta_mul x y
  have hx : schwarzEuler (X : PowerSeries ℚ) = X := by
    change X * derivative ℚ X = X
    simp
  have h1 : schwarzEuler (1 : PowerSeries ℚ) = 0 := by
    change X * derivative ℚ 1 = 0
    simp
  have hn (n : ℕ) : schwarzEuler (n : PowerSeries ℚ) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, map_add, ih, h1, add_zero]
  have h2 : schwarzEuler (2 : PowerSeries ℚ) = 0 := by simpa using hn 2
  have h8 : schwarzEuler (8 : PowerSeries ℚ) = 0 := by simpa using hn 8
  have h12 : schwarzEuler (12 : PowerSeries ℚ) = 0 := by simpa using hn 12
  have h15 : schwarzEuler (15 : PowerSeries ℚ) = 0 := by simpa using hn 15
  have h64 : schwarzEuler (64 : PowerSeries ℚ) = 0 := by simpa using hn 64
  simp only [digitMixed, schwarzLogL, franelE, franelD, franelL, pow_two,
    map_add, map_sub, mul, hx, h1, h2, h8, h12, h15, h64, map_zero]
  ring

end Q494
