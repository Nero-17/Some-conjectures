import EffectiveMargin
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Real.Pi.Bounds

open Real Set
namespace FujiiPaper

private theorem euler_constant_lt : eulerMascheroniConstant < 0.5782 := by
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' 512
  have hh : harmonic 512 ≤ (6.81652:ℚ) := by decide +kernel
  have hh' : (harmonic 512:ℝ) ≤ 6.81652 := by
    calc
      _ ≤ ((6.81652:ℚ):ℝ) := Rat.cast_le.mpr hh
      _ = _ := by norm_num
  simp only [eulerMascheroniSeq',show (512:ℕ) ≠ 0 by decide,if_false] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [show (512:ℝ)=2^9 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]

/-- Zeroth and logarithmic moments of the square smoothing use Gamma near one. -/
theorem square_gamma_bounds {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/20) :
    0.9715 < Gamma (1+v) ∧ deriv Gamma (1+v) < 0 := by
  have hd := (Real.hasDerivAt_Gamma_one.log (by rw [Gamma_one]; norm_num))
  have hc := convexOn_log_Gamma.deriv_le_slope (x := (1:ℝ)) (y := 1+v)
    (by norm_num : (0:ℝ)<1) (by linarith : 0<1+v) (by linarith) hd.differentiableAt
  rw [slope_def_field] at hc
  change deriv (fun x => log (Gamma x)) 1 ≤ _ at hc
  rw [hd.deriv] at hc
  simp only [Function.comp_apply,Gamma_one,log_one,div_one,sub_zero,add_sub_cancel_left] at hc
  have hl := (le_div_iff₀ hv).mp hc
  have hvγ := mul_le_mul_of_nonneg_right euler_constant_lt.le hv.le
  have hlow : -(0.5782/20:ℝ) ≤ log (Gamma (1+v)) := by linarith
  have hex := FiniteReversal.odd_taylor_le_exp 1 (by norm_num : (0:ℝ) ≤ 0.5782/20)
  have hnum : (0.9715:ℝ) < FiniteReversal.taylor (0.5782/20) 3 := by
    norm_num [FiniteReversal.taylor,Nat.factorial]
  have hm := exp_le_exp.mpr hlow
  rw [exp_log (Gamma_pos_of_pos (by linarith))] at hm
  have hmass := hnum.trans_le (hex.trans hm)
  refine ⟨hmass,?_⟩
  have hhalf : Gamma (3/2) < 0.9 := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
    nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.pi_lt_d2]
  have hd' : DifferentiableAt ℝ Gamma (1+v) :=
    Real.differentiableAt_Gamma (fun n => by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
  have hs := convexOn_Gamma.deriv_le_slope (x := 1+v) (y := 3/2)
    (by linarith : 0<1+v) (by norm_num : (0:ℝ)<3/2) (by linarith) hd'
  rw [slope_def_field] at hs
  exact hs.trans_lt (div_neg_of_neg_of_pos (by linarith) (by linarith))

open MeasureTheory Filter
open scoped Topology

/-- The two full exponential averages in the prime-square tangent estimate. -/
theorem square_gamma_moments {v : ℝ} (hv : 0 < v) :
    (∫ t : ℝ in Ioi 0, exp (-t)*t^v) = Gamma (1+v) ∧
    (∫ t : ℝ in Ioi 0, exp (-t)*t^v*log (t^v)) = v*deriv Gamma (1+v) := by
  have hx : 0 < 1+v := by linarith
  constructor
  · rw [Gamma_eq_integral hx]; simp only [add_sub_cancel_left]
  have heq : (∫ t : ℝ in Ioi 0, (t:ℂ)^(((1+v:ℝ):ℂ)-1) * (log t * exp (-t) : ℂ)) =
      ((∫ t : ℝ in Ioi 0, t^v*(log t*exp (-t)) : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left,← Complex.ofReal_cpow (show 0 ≤ t from ht.le)]
    push_cast; ring
  have hd := (Complex.hasDerivAt_GammaIntegral (s := ((1+v:ℝ):ℂ)) hx).real_of_complex
  rw [heq,Complex.ofReal_re] at hd
  have hgamma : HasDerivAt Gamma (∫ t : ℝ in Ioi 0, t^v*(log t*exp (-t))) (1+v) := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with x h
    exact congrArg Complex.re (Complex.Gamma_eq_integral (s := (x:ℂ)) h)
  rw [hgamma.deriv,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [log_rpow ht]; ring

/-- Integrability of the mass and logarithmic moment of the square smoothing. -/
theorem square_gamma_integrable {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => exp (-t)*t^v) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ => exp (-t)*t^v*log (t^v)) (Ioi 0) := by
  have hi {w : ℝ} (hw : 0 ≤ w) : IntegrableOn (fun t : ℝ => exp (-t)*t^w) (Ioi 0) := by
    simpa only [add_sub_cancel_left] using GammaIntegral_convergent (by linarith : 0 < 1+w)
  refine ⟨hi hv.le,?_⟩
  have hone : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by simpa using hi (w := 0) le_rfl
  apply (hone.add (hi (show 0 ≤ v+v by positivity))).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := rpow_pos_of_pos (show 0<t from ht) v
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h₂
  have lo := mul_le_mul_of_nonneg_left h₂ hp.le
  have up := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at lo
  change ‖exp (-t)*t^v*log (t^v)‖ ≤ exp (-t)+exp (-t)*t^(v+v)
  rw [Real.norm_eq_abs,abs_le,rpow_add ht v v]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left lo (exp_pos (-t)).le,
      mul_nonneg (exp_pos (-t)).le (sq_nonneg (t^v)),mul_pos (exp_pos (-t)) hp]
  · nlinarith [mul_le_mul_of_nonneg_left up (exp_pos (-t)).le,exp_pos (-t),mul_pos (exp_pos (-t)) hp]

theorem square_full_tangent_lower {v y : ℝ} (hv : 0 < v) (hv' : v ≤ 1/20) (hy : 0 < y) :
    (y+2)*Gamma (1+v) <
      ∫ t : ℝ in Ioi 0, (y+2)*(exp (-t)*t^v) - (2+8/y)*(exp (-t)*t^v*log (t^v)) := by
  obtain ⟨hm,hl⟩ := square_gamma_integrable hv
  rw [integral_sub (hm.const_mul _) (hl.const_mul _),integral_const_mul,integral_const_mul,
    (square_gamma_moments hv).1,(square_gamma_moments hv).2]
  have h := (square_gamma_bounds hv hv').2
  have := mul_neg_of_pos_of_neg (show 0 < 2+8/y by positivity) (mul_neg_of_pos_of_neg hv h)
  linarith

end FujiiPaper
