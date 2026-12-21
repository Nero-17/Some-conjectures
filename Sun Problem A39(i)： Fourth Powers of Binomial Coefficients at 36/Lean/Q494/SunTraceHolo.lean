import Q494.SunLaws

namespace Q494.Modular
open Q494.Eta Filter Topology

theorem sunTheta_reg (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ (sunTheta sunU) z := by
  have ha : AnalyticAt ℂ sunU z := by
    apply DifferentiableOn.analyticAt (s := {x : ℂ | 0 < x.im})
    · exact fun w hw => (sunU_regular w hw).2.differentiableWithinAt
    · exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hn : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact ((ha.deriv.div ha (sunU_regular z hz).1).neg).div analyticAt_const hn

theorem sun_trace_clear (p : ℕ) [NeZero p] (z : ℂ) (hz : 0 < z.im)
    (hz0 : actualX z = 0 → sunTheta sunU z = 0) :
    actualX z * (∑ i : Option (ZMod p), traceRoot p (sunH sunU) (hecke p i) z) =
      ∑ i : Option (ZMod p), (p : ℂ) * sunTheta sunU z *
        (slashTwo (sunH sunU) (hecke p i) z)⁻¹ := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : actualX z * sunH sunU z = sunTheta sunU z := by
    change actualX z * (1 / actualX z * sunTheta sunU z) = sunTheta sunU z
    by_cases h : actualX z = 0
    · rw [hz0 h, mul_zero, mul_zero]
    rw [← mul_assoc, mul_one_div_cancel h, one_mul]
  rw [traceRoot, div_eq_mul_inv, ← mul_assoc, mul_left_comm (actualX z),hc]

theorem sun_trace_holo (p : ℕ) [NeZero p]
    (hz0 : ∀ z : ℂ, 0 < z.im → actualX z = 0 → sunTheta sunU z = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => actualX w * ∑ i : Option (ZMod p),
      traceRoot p (sunH sunU) (hecke p i) w) z := by
  have hsum (s : Finset (Option (ZMod p))) :
      AnalyticAt ℂ (fun w => ∑ i ∈ s, (p : ℂ) * sunTheta sunU w *
        (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert a s h ih =>
      simp only [Finset.sum_insert h]
      exact ((analyticAt_const.mul (sunTheta_reg z hz)).mul (hi a z hz)).add ih
  apply (hsum Finset.univ).congr
  have hopen : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  exact hopen.mono fun w hw => (sun_trace_clear p w hw (hz0 w hw)).symm

end Q494.Modular

