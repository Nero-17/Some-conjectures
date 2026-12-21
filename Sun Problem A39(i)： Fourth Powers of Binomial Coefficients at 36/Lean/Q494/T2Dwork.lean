import Q494.Defs

namespace Q494

variable {S : Type*} [CommRing S]

/-- The trace equation is cleared using T/w = 1 + p Z.
Only the sum F(w) + θF(w) needs to be cancelled. -/
theorem dwork_of_digit_trace {p A B Z Ft Fw dFw FT : S}
    (hp : p ^ 2 = 0)
    (hdigit : Ft = A * Fw + p * B * dFw)
    (htrace : (A - p * B) * (1 + p * Z) * FT = Ft)
    (htaylor : FT = Fw + p * Z * dFw)
    (hu : IsUnit (Fw + dFw)) :
    p * (A * Z - B) = 0 ∧ Ft = A * FT := by
  rw [htaylor] at htrace
  have h : p * (A * Z - B) = 0 := by
    apply hu.mul_left_cancel
    linear_combination htrace + hdigit +
      (B * Z * Fw - A * Z ^ 2 * dFw + B * Z * dFw + p * B * Z ^ 2 * dFw) * hp
  refine ⟨h, ?_⟩
  rw [htaylor]
  linear_combination hdigit - dFw * h

/-- The ratio is written as a cross product, so the only cancellations
are the two shifted cusp values. -/
theorem transport_of_dwork_ratio {p A B Z Ay R Cstar Fx Fy FT FT3 : S}
    (hx : p * (A * Z - B) = 0 ∧ Fx = A * FT)
    (hy : Fy = Ay * FT3)
    (hratio : FT * Fy = R * (1 + p * Z * Cstar) * (FT3 * Fx))
    (hu : IsUnit FT) (hu3 : IsUnit FT3) :
    Ay = R * (A + p * Cstar * B) := by
  rw [hy, hx.2] at hratio
  apply (hu.mul hu3).mul_left_cancel
  linear_combination hratio + FT * FT3 * R * Cstar * hx.1

/-- Apply the digit and trace equations at q and q³ before transport. -/
theorem transport_of_digit_trace
    {p A B Z Ay By Zy R Cstar Fx Fy Fw dFw Fw3 dFw3 FT FT3 : S}
    (hp : p ^ 2 = 0)
    (hdigit : Fx = A * Fw + p * B * dFw)
    (htrace : (A - p * B) * (1 + p * Z) * FT = Fx)
    (htaylor : FT = Fw + p * Z * dFw)
    (hw : IsUnit (Fw + dFw))
    (hdigit3 : Fy = Ay * Fw3 + p * By * dFw3)
    (htrace3 : (Ay - p * By) * (1 + p * Zy) * FT3 = Fy)
    (htaylor3 : FT3 = Fw3 + p * Zy * dFw3)
    (hw3 : IsUnit (Fw3 + dFw3))
    (hratio : FT * Fy = R * (1 + p * Z * Cstar) * (FT3 * Fx))
    (hu : IsUnit FT) (hu3 : IsUnit FT3) :
    Ay = R * (A + p * Cstar * B) :=
  transport_of_dwork_ratio
    (dwork_of_digit_trace hp hdigit htrace htaylor hw)
    (dwork_of_digit_trace hp hdigit3 htrace3 htaylor3 hw3).2 hratio hu hu3

end Q494
