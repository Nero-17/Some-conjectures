import Q494.SunInvH

namespace Q494.Modular

/-- At the cusp the parameter is q times its regular factor B(q). -/
theorem sunInvH_eq_q_inv_div (z q : ℂ) (B F : ℂ → ℂ)
    (ht : sunT sunU z = q * B q)
    (hθ : sunTheta sunU z = F (q * B q)) :
    sunInvH z = q⁻¹ / (B q * F (q * B q)) := by
  rw [sunInvH_eq, sunH, ht, hθ, mul_assoc, one_div, mul_inv_rev, div_eq_mul_inv,
    mul_comm]

theorem q_mul_sunInvH_eq (z q : ℂ) (B F : ℂ → ℂ) (hq : q ≠ 0)
    (ht : sunT sunU z = q * B q)
    (hθ : sunTheta sunU z = F (q * B q)) :
    q * sunInvH z = 1 / (B q * F (q * B q)) := by
  rw [sunInvH_eq_q_inv_div z q B F ht hθ, ← mul_div_assoc, mul_inv_cancel₀ hq]

end Q494.Modular
