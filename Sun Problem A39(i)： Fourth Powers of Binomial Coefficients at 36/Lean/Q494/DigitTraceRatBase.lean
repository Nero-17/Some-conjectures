import Q494.WMatrixRat
import Q494.DigitWTheta

namespace Q494
open PowerSeries

def DigitRat (p : ℕ) (F : PowerSeries ℚ) (f : PowerSeries (ZMod (p^2))) : Prop :=
  ∀ n < p, wmRat p (coeff n F) (coeff n f)

namespace DigitRat
variable {p : ℕ} {F G : PowerSeries ℚ} {f g : PowerSeries (ZMod (p^2))}

theorem add (h : DigitRat p F f) (k : DigitRat p G g) : DigitRat p (F+G) (f+g) := by
  intro n hn
  rw [map_add, map_add]
  exact (h n hn).add (k n hn)

theorem sub (h : DigitRat p F f) (k : DigitRat p G g) : DigitRat p (F-G) (f-g) := by
  intro n hn
  rw [map_sub, map_sub]
  exact (h n hn).sub (k n hn)

theorem mul (h : DigitRat p F f) (k : DigitRat p G g) : DigitRat p (F*G) (f*g) := by
  intro n hn
  rw [coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j G),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i f * coeff j g)]
  apply wmRat.sum
  intro i hi
  exact (h i (by omega)).mul (k (n-i) (by omega))

theorem sq (h : DigitRat p F f) : DigitRat p (F^2) (f^2) := by
  simpa only [pow_two] using h.mul h

theorem theta (h : DigitRat p F f) : DigitRat p (digitTheta F) (digitTheta f) := by
  intro n hn
  cases n with
  | zero =>
    simp only [digitTheta, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
    simpa using wmRat_nat p 0
  | succ i =>
    rw [digitTheta, digitTheta, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_derivative, coeff_derivative]
    simpa [mul_comm] using (h (i+1) hn).mul (wmRat_nat p (i+1))

theorem zero (h : DigitRat p F f) (he : F = 0) : X^p ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  have hc := h n hn
  rw [he, map_zero] at hc
  exact hc.zero

end DigitRat
end Q494
