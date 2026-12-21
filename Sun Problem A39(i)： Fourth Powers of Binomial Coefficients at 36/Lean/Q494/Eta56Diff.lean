import Q494.Eta56U
import Q494.Transfer56Shift
import Q494.Schwarz56Jet
import Q494.DigitWDeriv

namespace Q494.Modular
open Filter Topology Function Q494.Eta Q494.Eta.XCert PowerSeries
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem eta56_diff_mem {e : PowerSeries ℤ}
    (hu : ((fun z => Periodic.qParam 1 z * sunU z), PowerSeries.map (Int.castRingHom ℂ) e) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    ((fun z => Periodic.qParam 1 z * deriv sunU z / (2*Real.pi*Complex.I)),
      PowerSeries.map (Int.castRingHom ℂ) (digitTheta e - e)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  have hn (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _
  have hq : Tendsto q l (𝓝 0) := by
    have hh := inert_q_tendsto.pow 31
    rw [zero_pow (by decide : (31 : ℕ) ≠ 0)] at hh
    exact hh.congr' (Eventually.of_forall fun z => (inertQ_pow31 z).symm)
  haveI : l.NeBot := (UpperHalfPlane.tendsto_coe_atImInfty :
    Tendsto (fun z : UpperHalfPlane => (z : ℂ)) UpperHalfPlane.atImInfty l).neBot
  let H := fun x => theta24A x / theta24B x
  have hz (m : ℕ) (hm : 0 < m) : etaEuler 0 m = 1 := by
    have h (i : ℕ) : (1 : ℂ) - 0 ^ (m * (i+1)) = 1 := by
      rw [zero_pow (by positivity : m * (i+1) ≠ 0), sub_zero]
    simp [etaEuler, h]
  have ha : AnalyticAt ℂ theta24A 0 :=
    ((etaEuler_analyticAt_zero (m := 1) (by decide)).mul
      (etaEuler_analyticAt_zero (m := 2) (by decide))).pow 2
  have hb : AnalyticAt ℂ theta24B 0 :=
    ((etaEuler_analyticAt_zero (m := 5) (by decide)).mul
      (etaEuler_analyticAt_zero (m := 10) (by decide))).pow 2
  have hr : AnalyticAt ℂ H 0 := ha.div hb (by
    simp [theta24B, hz 5 (by decide), hz 10 (by decide)])
  have he (z : ℂ) : q z * sunU z = H (q z) := by
    rw [theta24U_expr]
    change q z * (theta24A (q z) / (q z * theta24B (q z))) = theta24A (q z) / theta24B (q z)
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    calc
      _ = (q z * (q z)⁻¹) * (theta24A (q z) * (theta24B (q z))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hn z), one_mul]
  have hs := (jet56_shift hq hn H hr (PowerSeries.map (Int.castRingHom ℂ) e)
    (curve50_eventual hn (Eventually.of_forall fun z => (he z).symm) hu)).1
  rw [map_sub, digit_theta_map]
  refine curve50_eventual hn ?_ hs
  let c : ℂ := 2*Real.pi*Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hq' (z : ℂ) : q z = Complex.exp (c*z) := by
    simp only [q, Periodic.qParam, Complex.ofReal_one, div_one, c]
    <;> congr 1 <;> ring
  filter_upwards [hq.eventually hr.eventually_analyticAt] with z h
  change q z * deriv sunU z / c = schwarzShift H (q z)
  rw [div_eq_iff hc, mul_comm _ c, hq']
  rw [hq'] at h
  exact (schwarz56_exp_jet sunU H z c h (Eventually.of_forall fun w => by
    rw [← hq']; exact he w)).1

end Q494.Modular
