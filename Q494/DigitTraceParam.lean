import Q494.DigitTraceIdentity
import Q494.DigitTraceRat
import Q494.DigitTraceLog
import Q494.DigitTraceSquare
import Q494.CuspParam

namespace Q494
open PowerSeries

theorem digit_trace_wr (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (S : PowerSeries (ZMod (p^2))) (hs : constantCoeff S = 1) (hsq : S^2 = franelD X) :
    let F := PowerSeries.mk (franelCoeff (p^2))
    let G := PowerSeries.mk (logCoeff (p^2))
    X^p ∣ (F^2 + F*digitTheta G - G*digitTheta F)*S - F := by
  intro F G
  have hf : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F,franelCoeff]
  have h := digit_rat_F p
  have k := digit_rat_G p
  have w := (h.sq.add (h.mul k.theta)).sub (k.mul h.theta)
  exact digit_trace_square p hp _ F S (digit_trace_const F G hf) hf hs hsq
    (((w.sq.mul (digit_rat_D p)).sub h.sq).zero (sub_eq_zero.mpr digit_trace_Q))

theorem digit_trace_hlog (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (B S : PowerSeries (ZMod (p^2))) (hb : constantCoeff B = 1)
    (hs : constantCoeff S = 1) (hsq : S^2 = franelD X)
    (hparam : digitTheta (X*B) = X*B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) *
      subst (X*B) S) :
    ∀ Q : PowerSeries (ZMod (p^2)), constantCoeff Q = 0 →
      subst Q (X*B) = X → subst (X*B) Q = X →
      X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (subst Q B) +
        subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))) := by
  intro Q hq hqt htq
  have h := cusp_param_inverse B Q _ S hb hq hqt htq hparam
  apply digit_log_of_wr p _ _ S _ _ hs h (digit_trace_wr p hp S hs hsq)
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp [franelCoeff]

end Q494
