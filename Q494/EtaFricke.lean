import Q494.EtaFrickePower
import Q494.EtaJoin

namespace Q494.Eta
open ModularForm

theorem quotient_fricke_pow (z : ℂ) (hz : 0 < z.im) :
    quotient eta uRow (-1/(10*z)) ^ 12 * quotient eta uRow z ^ 12 = 25^12 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h5 : 0 < (5*z).im := by simp [Complex.mul_im]; positivity
  have h10 : 0 < (10*z).im := by simp [Complex.mul_im]; positivity
  have e1 : eta z ≠ 0 := eta_ne_zero hz
  have e2 : eta (2*z) ≠ 0 := eta_ne_zero h2
  have e5 : eta (5*z) ≠ 0 := eta_ne_zero h5
  have e10 : eta (10*z) ≠ 0 := eta_ne_zero h10
  rw [u_formula, u_formula,
    show 2 * (-1/(10*z)) = -1/(5*z) by field_simp <;> ring,
    show 5 * (-1/(10*z)) = -1/(2*z) by field_simp <;> ring,
    show 10 * (-1/(10*z)) = -1/z by field_simp <;> ring,
    ← pow_mul, ← pow_mul, show 2*12 = (24 : ℕ) by decide]
  rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow (eta z), mul_pow (eta (5*z)),
    eta_fricke_pow _ h10, eta_fricke_pow _ h5, eta_fricke_pow _ h2, eta_fricke_pow _ hz]
  generalize eta (2*z) = a at e2 ⊢
  generalize eta (5*z) = b at e5 ⊢
  generalize eta (10*z) = c at e10 ⊢
  generalize eta z = d at e1 ⊢
  field_simp <;> ring

end Q494.Eta
