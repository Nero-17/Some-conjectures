import Q494.Theta24Expr

namespace Q494.Eta.XCert
open Filter Topology Function Q494.Modular
variable {ι : Type*} {l : Filter ι}
set_option maxHeartbeats 1800000

private theorem euler_zero (m : ℕ) (hm : 0 < m) : etaEuler 0 m = 1 := by
  have hz (i : ℕ) : (1 : ℂ) - 0 ^ (m * (i+1)) = 1 := by
    rw [zero_pow (by positivity : m * (i+1) ≠ 0), sub_zero]
  simp [etaEuler, hz]

private theorem regA : AnalyticAt ℂ theta24A 0 :=
  ((etaEuler_analyticAt_zero (m := 1) (by decide)).mul
    (etaEuler_analyticAt_zero (m := 2) (by decide))).pow 2

private theorem regB : AnalyticAt ℂ theta24B 0 :=
  ((etaEuler_analyticAt_zero (m := 5) (by decide)).mul
    (etaEuler_analyticAt_zero (m := 10) (by decide))).pow 2

private theorem zeroA : theta24A 0 = 1 := by
  simp [theta24A, euler_zero _ (by decide : 0 < 1), euler_zero _ (by decide : 0 < 2)]

private theorem zeroB : theta24B 0 = 1 := by
  simp [theta24B, euler_zero _ (by decide : 0 < 5), euler_zero _ (by decide : 0 < 10)]

theorem sunX_limit (z : ι → ℂ)
    (hz : Tendsto (fun i => Periodic.qParam 1 (z i)) l (𝓝 0)) :
    Tendsto (fun i => Periodic.qParam 1 (z i) * actualX (z i)) l (𝓝 1) := by
  have ha := regA.continuousAt.tendsto.comp hz
  have hb := regB.continuousAt.tendsto.comp hz
  rw [zeroA] at ha
  rw [zeroB] at hb
  have hh := ((ha.div hb one_ne_zero).add (hz.const_mul 6)).add
    (((hz.pow 2).const_mul 25).mul (hb.div ha one_ne_zero))
  simp only [one_div,inv_one,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero] at hh
  refine hh.congr' (Eventually.of_forall (fun i => ?_))
  change theta24A _ / theta24B _ + 6 * Periodic.qParam 1 (z i) +
      25 * Periodic.qParam 1 (z i)^2 * (theta24B _ / theta24A _) =
      Periodic.qParam 1 (z i) * (sunU (z i) + 6 + 25 / sunU (z i))
  rw [theta24U_expr]
  have hq : Periodic.qParam 1 (z i) ≠ 0 := Complex.exp_ne_zero _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  generalize Periodic.qParam 1 (z i) = q at *
  linear_combination -(theta24A q * (theta24B q)⁻¹) * (mul_inv_cancel₀ hq)

theorem sunTheta_limit (z : ι → ℂ)
    (hz : Tendsto (fun i => Periodic.qParam 1 (z i)) l (𝓝 0)) :
    Tendsto (fun i => sunTheta sunU (z i)) l (𝓝 1) := by
  have ha := regA.continuousAt.tendsto.comp hz
  have hb := regB.continuousAt.tendsto.comp hz
  have da := regA.deriv.continuousAt.tendsto.comp hz
  have db := regB.deriv.continuousAt.tendsto.comp hz
  rw [zeroA] at ha
  rw [zeroB] at hb
  have hh := (((ha.mul hb).sub ((hz.mul da).mul hb)).add (ha.mul (hz.mul db))).div
    (ha.mul hb) (by simp)
  simp only [one_mul,zero_mul,sub_zero,add_zero,div_one] at hh
  apply hh.congr'
  filter_upwards [hz.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))] with i hi
  have him : 0 < (z i).im := by
    change ‖Periodic.qParam 1 (z i)‖ < 1 at hi
    rw [Periodic.qParam, Complex.norm_exp, Real.exp_lt_one_iff] at hi
    simp [Complex.mul_re,Complex.mul_im] at hi
    nlinarith [Real.pi_pos]
  exact (theta24Theta_expr (z i) him).symm

theorem sunH_limit (z : ι → ℂ)
    (hz : Tendsto (fun i => Periodic.qParam 1 (z i)) l (𝓝 0)) :
    Tendsto (fun i => sunH sunU (z i) / Periodic.qParam 1 (z i)) l (𝓝 1) := by
  have hh := (sunTheta_limit z hz).div (sunX_limit z hz) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' (Eventually.of_forall (fun i => ?_))
  change sunTheta sunU (z i) / (Periodic.qParam 1 (z i) * actualX (z i)) =
    (1 / actualX (z i) * sunTheta sunU (z i)) / Periodic.qParam 1 (z i)
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ac_rfl

end Q494.Eta.XCert
