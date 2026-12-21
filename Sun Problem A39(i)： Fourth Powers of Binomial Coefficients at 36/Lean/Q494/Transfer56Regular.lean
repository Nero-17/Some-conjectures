import Q494.EtaEulerHolomorphic
import Q494.EtaScaledX
import Q494.DigitTracePrincipal
import Q494.SchwarzQJet

namespace Q494.Modular
open Filter Function UpperHalfPlane Eta Topology

private theorem transfer56_euler_zero (m : ℕ) (hm : 0 < m) : etaEuler 0 m = 1 := by
  have hz (i : ℕ) : (1 : ℂ) - 0 ^ (m * (i+1)) = 1 := by
    rw [zero_pow (by positivity : m * (i+1) ≠ 0), sub_zero]
  simp [etaEuler, hz]

theorem transfer56_regular_analytic : AnalyticAt ℂ scaledX 0 := by
  have ha := (etaEuler_analyticAt_zero (m := 1) (by decide)).mul
    (etaEuler_analyticAt_zero (m := 2) (by decide))
  have hb := (etaEuler_analyticAt_zero (m := 5) (by decide)).mul
    (etaEuler_analyticAt_zero (m := 10) (by decide))
  have ha0 : etaEuler 0 1 * etaEuler 0 2 ≠ 0 := by
    simp [transfer56_euler_zero 1 (by decide), transfer56_euler_zero 2 (by decide)]
  have hb0 : etaEuler 0 5 * etaEuler 0 10 ≠ 0 := by
    simp [transfer56_euler_zero 5 (by decide), transfer56_euler_zero 10 (by decide)]
  have hi : AnalyticAt ℂ (fun q : ℂ => q) 0 := analyticAt_id
  exact (((ha.div hb hb0).pow 2).add (analyticAt_const.mul hi)).add
    ((analyticAt_const.mul (hi.pow 2)).mul ((hb.div ha ha0).pow 2))

theorem transfer56_regular : ∀ᶠ z : ℍ in atImInfty, actualX (z : ℂ) ≠ 0 ∧
    (actualX (z : ℂ)-16)*(actualX (z : ℂ)+4) ≠ 0 ∧
    schwarzShift scaledX (Periodic.qParam 1 (z : ℂ)) ≠ 0 := by
  have hx := XCert.sunX_limit (fun z : ℍ => (z : ℂ)) digit_principal_q
  have hs := (schwarzShift_analytic transfer56_regular_analytic).continuousAt.tendsto.comp
    digit_principal_q
  filter_upwards [hx.eventually_ne one_ne_zero,
    (hx.sub (digit_principal_q.mul_const 16)).eventually_ne (by simp : (1 : ℂ)-0*16 ≠ 0),
    (hx.add (digit_principal_q.mul_const 4)).eventually_ne (by simp : (1 : ℂ)+0*4 ≠ 0),
    hs.eventually_ne (by simp [schwarzShift, scaledX_zero] : schwarzShift scaledX 0 ≠ 0)]
    with z h0 h16 h4 hd
  refine ⟨right_ne_zero_of_mul h0, mul_ne_zero ?_ ?_, hd⟩
  · exact right_ne_zero_of_mul (show Periodic.qParam 1 (z : ℂ) * (actualX (z : ℂ)-16) ≠ 0 by
      rw [mul_sub]; exact h16)
  · exact right_ne_zero_of_mul (show Periodic.qParam 1 (z : ℂ) * (actualX (z : ℂ)+4) ≠ 0 by
      rw [mul_add]; exact h4)

end Q494.Modular

