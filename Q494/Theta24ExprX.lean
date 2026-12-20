import Q494.Theta24ExprBase

namespace Q494.Modular

theorem theta24X_expr (z : ℂ) (hz : 0 < z.im) :
    let q := Function.Periodic.qParam 1 z
    q * Eta.xOfU (sunU z) =
      (theta24A q ^ 2 + 6*q*theta24A q*theta24B q + 25*q^2*theta24B q^2) /
        (theta24A q * theta24B q) := by
  let q := Function.Periodic.qParam 1 z
  have hu := (sunU_regular z hz).1
  have hc := Eta.qX_cross_of_eta z hu
  change q * Eta.xOfU (sunU z) * (theta24A q * theta24B q) =
    theta24A q ^ 2 + 6*q*(theta24A q * theta24B q) + 25*q^2*theta24B q^2 at hc
  have he : sunU z = q⁻¹ * (theta24A q / theta24B q) := by
    unfold sunU theta24A theta24B
    rw [Eta.eta_u_product, div_pow]
  rw [he] at hu
  have ha : theta24A q ≠ 0 := by intro h; simp [h] at hu
  have hb : theta24B q ≠ 0 := by intro h; simp [h] at hu
  apply (eq_div_iff (mul_ne_zero ha hb)).2
  simpa only [mul_assoc] using hc

end Q494.Modular
