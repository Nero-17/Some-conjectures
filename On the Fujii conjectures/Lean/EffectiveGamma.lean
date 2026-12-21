import GammaVertical
import EffectiveContour
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Real Set MeasureTheory
open scoped ComplexConjugate
namespace FujiiPaper

/-- The normalized Gamma modulus is nondecreasing along a horizontal line. -/
theorem gamma_horizontal_compare {z : ℂ} {b : ℝ} (hz : 0 < z.re) (hb : 0 < b) :
    ‖Complex.Gamma z‖*Gamma (z.re+b) ≤ ‖Complex.Gamma (z+b)‖*Gamma z.re := by
  have normB : ‖Complex.betaIntegral z b‖ ≤ (Complex.betaIntegral (z.re:ℂ) b).re := by
    simp only [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have h : (∫ t : ℝ in Ioo 0 1, ((‖(t:ℂ)^(z-1)*(1-(t:ℂ))^((b:ℂ)-1)‖:ℝ):ℂ)) =
        ∫ t : ℝ in Ioo 0 1, (t:ℂ)^((z.re:ℂ)-1)*(1-(t:ℂ))^((b:ℂ)-1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub (1:ℝ) t,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
        Complex.sub_re,Complex.sub_re]
      push_cast
      simp only [Complex.ofReal_re,Complex.one_re]
      simp only [Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
      push_cast; rfl
    rw [← h,integral_complex_ofReal,Complex.ofReal_re]
  have H := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral hz (show 0<(b:ℂ).re from hb))
  rw [norm_mul,norm_mul,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg (Gamma_pos_of_pos hb).le] at H
  have R := congrArg Complex.re (Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0<((z.re:ℝ):ℂ).re from hz) (show 0<(b:ℂ).re from hb))
  rw [← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at R
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at R
  apply le_of_mul_le_mul_right (a := Gamma b) _ (Gamma_pos_of_pos hb)
  calc
    _ = ‖Complex.Gamma (z+b)‖*(‖Complex.betaIntegral z b‖*Gamma (z.re+b)) := by rw [mul_right_comm,H]; ring
    _ ≤ ‖Complex.Gamma (z+b)‖*((Complex.betaIntegral (z.re:ℂ) b).re*Gamma (z.re+b)) := by gcongr
    _ = _ := by rw [mul_comm _ (Gamma (z.re+b)),← R]; ring

private theorem gamma_line_one_sq {t : ℝ} (ht : 0<t) :
    ‖Complex.Gamma (1+(t:ℂ)*Complex.I)‖^2 = π*t/sinh (π*t) := by
  let z : ℂ := (t:ℂ)*Complex.I
  have hn : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hc : 1-z = conj (1+z) := by simp [z,sub_eq_add_neg]
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [hc,Complex.Gamma_conj,norm_mul,Complex.norm_conj,norm_div] at h
  have hr := congrArg norm (Complex.Gamma_add_one z hn)
  rw [add_comm,norm_mul] at hr
  have hnz : ‖z‖ = t := by simp [z,abs_of_pos ht]
  have hs : ‖Complex.sin (↑π*z)‖ = sinh (π*t) := by
    dsimp only [z]
    rw [← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,norm_mul,← Complex.ofReal_sinh,
      Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by rw [sinh_eq]; have := exp_lt_exp.mpr (show -(π*t)<π*t by nlinarith [mul_pos pi_pos ht]); linarith)]
  rw [hs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos] at h
  rw [hnz] at hr
  change ‖Complex.Gamma (1+z)‖^2 = _
  calc
    _ = t*(‖Complex.Gamma z‖*‖Complex.Gamma (1+z)‖) := by rw [← mul_assoc,← hr]; ring
    _ = _ := by rw [h]; ring

private theorem gamma_line_one_decay (t : ℝ) :
    ‖Complex.Gamma (1+(t:ℂ)*Complex.I)‖ ≤ (15/8)*exp (-|t|) := by
  suffices pos_case : ∀ x : ℝ, 0 ≤ x → ‖Complex.Gamma (1+(x:ℂ)*Complex.I)‖ ≤ (15/8)*exp (-x) by
    rcases le_total 0 t with ht|ht
    · simpa only [abs_of_nonneg ht] using pos_case t ht
    · have h := pos_case (-t) (neg_nonneg.mpr ht)
      rw [show 1+((-t:ℝ):ℂ)*Complex.I = conj (1+(t:ℂ)*Complex.I) by simp,
        Complex.Gamma_conj,Complex.norm_conj] at h
      simpa only [abs_of_nonpos ht] using h
  intro x hx
  by_cases hsmall : x ≤ 1/2
  · have h := gamma_norm_le_real (z := 1+(x:ℂ)*Complex.I) (by simp)
    simp only [Complex.add_re,Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Gamma_one] at h
    have hs : exp (1/2:ℝ)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    have he : exp (1/2:ℝ) < 15/8 := by nlinarith [exp_one_lt_d9,sq_nonneg (exp (1/2:ℝ)-15/8)]
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul h (exp_le_exp.mpr hsmall) (exp_pos x).le zero_le_one).trans (by simpa using he.le)
  have xp : 0 < x := by linarith
  have he : exp (-(π*x)) ≤ exp (π*x)/3 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul,← exp_add]
    have harg : (2:ℝ) ≤ π*x+π*x := by nlinarith [mul_pos (sub_pos.mpr pi_gt_three) xp]
    exact (show (3:ℝ) ≤ exp 2 by linarith [add_one_le_exp (2:ℝ)]).trans (exp_le_exp.mpr harg)
  have hsh : exp (π*x)/3 ≤ sinh (π*x) := by rw [sinh_eq]; linarith
  have hshp : 0 < sinh (π*x) := lt_of_lt_of_le (by positivity) hsh
  have key : 3*π*x*exp (2*x) ≤ (15/8:ℝ)^2*exp (π*x) := by
    have he₁ := add_one_le_exp (x-1)
    have he₂ : exp 1*x ≤ exp x := by
      have h := mul_le_mul_of_nonneg_left he₁ (exp_pos 1).le
      rw [← exp_add,show 1+(x-1)=x by ring] at h; linarith
    have hc : 3*π ≤ (15/8:ℝ)^2*exp 1 := by linarith [pi_lt_d2,exp_one_gt_d9]
    have h₃ : 3*π*x ≤ (15/8:ℝ)^2*exp x := by
      nlinarith only [mul_le_mul_of_nonneg_right hc hx,mul_le_mul_of_nonneg_left he₂ (by norm_num : (0:ℝ) ≤ (15/8)^2)]
    have h₄ := mul_le_mul_of_nonneg_right h₃ (exp_pos (2*x)).le
    rw [mul_assoc ((15/8:ℝ)^2),← exp_add] at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_three.le) hx])) (by norm_num))
  have hs := gamma_line_one_sq xp
  rw [eq_div_iff hshp.ne'] at hs
  have hp : 0 ≤ ‖Complex.Gamma (1+(x:ℂ)*Complex.I)‖^2 := by positivity
  have hcmp := mul_le_mul_of_nonneg_left hsh hp
  have hs' : ‖Complex.Gamma (1+(x:ℂ)*Complex.I)‖^2*exp (2*x) ≤ (15/8:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := exp (π*x)) _ (exp_pos _)
    nlinarith only [key,mul_le_mul_of_nonneg_right (show ‖Complex.Gamma (1+(x:ℂ)*Complex.I)‖^2*exp (π*x) ≤ 3*π*x by linarith) (exp_pos (2*x)).le]
  rw [two_mul,exp_add] at hs'
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  nlinarith only [hs',sq_nonneg (‖Complex.Gamma (1+(x:ℂ)*Complex.I)‖*exp x-15/8)]

/-- An explicit exponential majorant on the entire strip used by the
first-order effective shift. -/
theorem gamma_effective_strip {z : ℂ} (hl : 3/4 ≤ z.re) (hu : z.re ≤ 1) :
    ‖Complex.Gamma z‖ ≤ 2.5*exp (-|z.im|) := by
  have hz : 0 < z.re := by linarith
  have line := gamma_line_one_decay z.im
  have hr : z+(1-z.re:ℝ) = 1+(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp <;> ring
  rcases hu.eq_or_lt with h|h
  · have he : z = 1+(z.im:ℂ)*Complex.I := by simpa [h] using hr
    calc
      _ = ‖Complex.Gamma (1+(z.im:ℂ)*Complex.I)‖ := congrArg (fun w => ‖Complex.Gamma w‖) he
      _ ≤ _ := line.trans (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)
  have hc := gamma_horizontal_compare (z := z) (b := 1-z.re) hz (by linarith)
  rw [hr,show z.re+(1-z.re)=1 by ring,Gamma_one,mul_one] at hc
  have hb := convexOn_Gamma.2 (x := 1) (y := 2) (by norm_num) (by norm_num)
    (sub_nonneg.mpr hu) hz.le (show 1-z.re+z.re=1 by ring)
  simp only [smul_eq_mul,mul_one,Gamma_one,Gamma_two] at hb
  rw [show 1-z.re+z.re*2 = z.re+1 by ring,Gamma_add_one hz.ne'] at hb
  have hg : Gamma z.re ≤ 4/3 := by
    nlinarith [mul_le_mul_of_nonneg_right hl (Gamma_pos_of_pos hz).le]
  have hmul := mul_le_mul line hg (Gamma_pos_of_pos hz).le (by positivity)
  exact hc.trans (hmul.trans_eq (by ring))

theorem gamma_effective_shift {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (t : ℝ) :
    ‖Complex.Gamma (1+(⟨-u-1/2,t⟩:ℂ)/a)‖ ≤ 2.5*exp (-|t|/45) := by
  have ap : 0<a := by linarith
  have hl : -(1/4:ℝ) ≤ (-u-1/2)/a := (le_div_iff₀ ap).mpr (by linarith)
  have hr : (-u-1/2)/a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ap.le
  have h := gamma_effective_strip (z := 1+(⟨-u-1/2,t⟩:ℂ)/a)
    (by simp only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]; linarith)
    (by simp only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]; linarith)
  simp only [Complex.add_im,Complex.one_im,zero_add,Complex.div_ofReal_im,abs_div,abs_of_pos ap] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg t) ap ha')

/-- With the Gamma factor controlled, only the beta logarithmic derivative
enters the pointwise estimate for the left vertical integral. -/
theorem effective_vertical_of_beta_bound {a u y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hBeta : ∀ t : ℝ, ‖logDeriv dirichletBeta (⟨-1/2,t⟩:ℂ)‖ ≤ 10+|t|) :
    ‖∫ t : ℝ, Complex.exp ((⟨-u-1/2,t⟩:ℂ)*y) *
      (Complex.Gamma (1+(⟨-u-1/2,t⟩:ℂ)/a)/(⟨-u-1/2,t⟩:ℂ)) *
      (-logDeriv dirichletBeta (⟨-1/2,t⟩:ℂ))‖/(2*π) < 100*exp ((-u-1/2)*y) :=
  effective_shifted_vertical hu (gamma_effective_shift ha ha' hu hu') hBeta

end FujiiPaper
