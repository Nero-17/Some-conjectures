import ZeroSeries

open Complex Set MeasureTheory
namespace FujiiPaper

private theorem laplace_endpoint_step {f g : ℝ → ℂ} {b y : ℝ} (hb : 0 ≤ b)
    (hf : ∀ u ∈ Icc 0 b, HasDerivAt f (g u) u) (hg : ContinuousOn g (Icc 0 b)) :
    (y:ℂ) * (∫ u in (0:ℝ)..b, (Real.exp (-y*u):ℂ)*f u) =
      f 0 - (Real.exp (-y*b):ℂ)*f b + ∫ u in (0:ℝ)..b, (Real.exp (-y*u):ℂ)*g u := by
  let w := fun u : ℝ => (Real.exp (-y*u):ℂ)
  have hw (u : ℝ) : HasDerivAt w ((-y:ℂ)*w u) u := by
    convert (((hasDerivAt_id u).const_mul (-y)).exp.ofReal_comp) using 1 <;> simp [w,mul_comm]
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun u => (hw u).continuousAt
  have hfc : ContinuousOn f (Icc 0 b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb (hc.continuousOn.mul hg)
  have hj := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb
    (continuousOn_const.mul (hc.continuousOn.mul hfc) : ContinuousOn (fun u => (y:ℂ)*(w u*f u)) _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => w u*f u)
    (f' := fun u => w u*g u-(y:ℂ)*(w u*f u)) (a := 0) (b := b) (fun u hu => by
      rw [uIcc_of_le hb] at hu
      convert (hw u).mul (hf u hu) using 1 <;> ring) (hi.sub hj)
  change IntervalIntegrable (fun u => w u * g u) volume 0 b at hi
  change IntervalIntegrable (fun u => (y:ℂ)*(w u*f u)) volume 0 b at hj
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul] at he
  have hz : w 0 = 1 := by simp [w]
  simp only [hz,one_mul] at he
  change (y:ℂ)*_ = f 0-w b*f b+_
  linear_combination -he

/-- Two endpoint coefficients and the exact finite-interval remainder. -/
theorem laplace_endpoint_two_terms {f g h : ℝ → ℂ} {b y : ℝ} (hb : 0 ≤ b) (hy : 0 < y)
    (hf : ∀ u ∈ Icc 0 b, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc 0 b, HasDerivAt g (h u) u) (hh : ContinuousOn h (Icc 0 b)) :
    (∫ u in Ioc 0 b, (Real.exp (-y*u):ℂ)*f u) =
      f 0 / y + g 0 / (y:ℂ)^2 -
      (Real.exp (-y*b):ℂ)*(f b / y + g b / (y:ℂ)^2) +
      (∫ u in Ioc 0 b, (Real.exp (-y*u):ℂ)*h u) / (y:ℂ)^2 := by
  have h₁ := laplace_endpoint_step (y := y) hb hf (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
  have h₂ := laplace_endpoint_step (y := y) hb hg hh
  simp only [intervalIntegral.integral_of_le hb] at h₁ h₂
  have hne : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have algebra (Y P Q S A B C D W : ℂ) (hn : Y ≠ 0)
      (e : Y*P = A-W*B+Q) (e' : Y*Q = C-W*D+S) :
      P = A/Y+C/Y^2-W*(B/Y+D/Y^2)+S/Y^2 := by
    rw [show P = (A-W*B+Q)/Y from (eq_div_iff hn).mpr ((mul_comm _ _).trans e),
      show Q = (C-W*D+S)/Y from (eq_div_iff hn).mpr ((mul_comm _ _).trans e')]
    field_simp
    ring
  exact algebra _ _ _ _ _ _ _ _ _ hne h₁ h₂

/-- The two endpoint terms at an actual critical-line zero, including
the finite upper endpoint and the integral of the second Mellin derivative. -/
theorem shifted_mellin_endpoint (kernel : MellinFamily) {a r y : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hy : 0 < y) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    let M := mellin (fun t => (kernel.K a r t : ℂ))
    (∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*M (ρ-u)) =
      M ρ / y - deriv M ρ / (y:ℂ)^2 -
      (Real.exp (-y*(1/8)):ℂ)*(M (ρ-1/8) / y - deriv M (ρ-1/8) / (y:ℂ)^2) +
      (∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*deriv (deriv M) (ρ-u)) / (y:ℂ)^2 := by
  intro M
  obtain ⟨F,hF,_,hM⟩ := kernel_mellin_analytic kernel ha hr
  have hA : AnalyticOnNhd ℂ M {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact ((hF z hz).differentiableAt.congr_of_eventuallyEq (f₁ := M) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw using (hM w hw).symm)).differentiableWithinAt
  have hz (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/8)) : 0 < (ρ-(u:ℂ)).re := by
    simp only [Complex.sub_re,Complex.ofReal_re,hρ]
    linarith [hu.2]
  have ht (u : ℂ) : HasDerivAt (fun w : ℂ => ρ-w) (-1) u := by simpa using (hasDerivAt_id u).const_sub ρ
  have step (f : ℂ → ℂ) (u : ℝ) (hf : DifferentiableAt ℂ f (ρ-(u:ℂ))) :
      HasDerivAt (fun v : ℝ => f (ρ-v)) (-deriv f (ρ-u)) u := by
    simpa using (hf.hasDerivAt.comp (u:ℂ) (ht u)).comp_ofReal
  have h := laplace_endpoint_two_terms (f := fun u : ℝ => M (ρ-u)) (g := fun u : ℝ => -deriv M (ρ-u))
    (h := fun u : ℝ => deriv (deriv M) (ρ-u)) (b := 1/8) (by norm_num) hy
    (fun u hu => step M u (hA _ (hz u hu)).differentiableAt)
    (fun u hu => by simpa using (step (deriv M) u (hA _ (hz u hu)).deriv.differentiableAt).neg)
    (fun u hu => ((hA _ (hz u hu)).deriv.deriv.continuousAt.comp
      (f := fun v : ℝ => ρ-(v:ℂ)) (by fun_prop)).continuousWithinAt)
  simpa only [Complex.ofReal_zero,sub_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    neg_div,sub_eq_add_neg,neg_zero,add_zero] using h

/-- A Cauchy bound on the concentric half disk, using the diameter of the image. -/
private theorem disk_derivative_bound {F : ℂ → ℂ} {z : ℂ} {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hf : DifferentiableOn ℂ F (Metric.ball z R)) (hb : ∀ w ∈ Metric.ball z R, ‖F w‖ ≤ B) :
    ∀ w ∈ Metric.ball z (R/2), ‖deriv F w‖ ≤ 6*B/R := by
  intro w hw
  have hs : Metric.ball w (R/2) ⊆ Metric.ball z R := by
    intro v hv
    exact (dist_triangle v w z).trans_lt (by linarith [Metric.mem_ball.mp hw,Metric.mem_ball.mp hv])
  have hw' := hs (Metric.mem_ball_self (by positivity))
  have hm : MapsTo F (Metric.ball w (R/2)) (Metric.ball (F w) (3*B)) := by
    intro v hv
    rw [Metric.mem_ball,dist_eq_norm]
    exact (norm_sub_le ..).trans_lt (by linarith [hb w hw', hb v (hs hv)])
  have hd := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hs) (hm.mono_right Metric.ball_subset_closedBall) (by positivity)
  exact hd.trans_eq (by ring)

theorem mellin_derivatives_zero_majorant_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ g : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} → ℝ, Summable g ∧
      ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      let M := mellin (fun t => (kernel.K a r t : ℂ))
      ∀ ρ u, u ∈ Icc (0:ℝ) (1/8) →
        (betaMultiplicity ρ.val : ℝ) * (‖M (ρ.val-u)‖ + ‖deriv M (ρ.val-u)‖ +
          ‖deriv (deriv M) (ρ.val-u)‖) ≤ g ρ := by
  obtain ⟨D,hD,hm⟩ := mellin_rapid_decay_box 3 (l := 1/4) (u := 1) (by norm_num) (by norm_num) ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨E,hE,he⟩ := scaled_gamma_strip 0 (l := 1/4) (u := 1) (by norm_num) (by norm_num) ha₀ haa
  let C := 27 * max D ((max E 1)^r₁)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨fun ρ => (5000*(8*C))*((betaMultiplicity ρ.val : ℝ)/(2+|ρ.val.im|)^3),
    beta_zero_height_summable.mul_left _,?_⟩
  intro a hₐ r hᵣ M
  have ha := ha₀.trans_le hₐ.1
  have hr := hr₀.trans_le hᵣ.1
  obtain ⟨F,hF,_,hM⟩ := kernel_mellin_analytic kernel ha hr
  have hA : AnalyticOnNhd ℂ M {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact ((hF z hz).differentiableAt.congr_of_eventuallyEq (f₁ := M) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw using (hM w hw).symm)).differentiableWithinAt
  have hstrip (z : ℂ) (hl : 1/4 ≤ z.re) (hh : z.re ≤ 1) : (2+|z.im|)^3*‖M z‖ ≤ C := by
    obtain ⟨w,hw,hv⟩ := kernel_branch_at kernel ha (z := z) (by linarith)
    by_cases h : 1 ≤ |z.im|
    · have hb := hm z a r w hl hh hₐ.1 hₐ.2 hᵣ.1 hᵣ.2 h hw
      rw [← hv r hr] at hb
      calc
        _ ≤ (3*|z.im|)^3*‖M z‖ := by gcongr; linarith
        _ = 27*(|z.im|^3*‖M z‖) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_left (hb.trans (le_max_left ..)) (by norm_num)
    · have hb := he z a hl hh hₐ.1 hₐ.2
      simp only [pow_zero,one_mul] at hb
      have hnorm : ‖M z‖ ≤ (max E 1)^r₁ := by
        rw [show M z = _ from hv r hr,mellin_lift_norm r w,hw]
        exact (Real.rpow_le_rpow (norm_nonneg _) (hb.trans (le_max_left ..)) hr.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_right ..) hᵣ.2)
      calc
        _ ≤ (3:ℝ)^3*‖M z‖ := by gcongr; linarith
        _ ≤ C := by simpa only [show (3:ℝ)^3=27 by norm_num] using mul_le_mul_of_nonneg_left (hnorm.trans (le_max_right D _)) (by norm_num : (0:ℝ)≤27)
  intro ρ u hu
  let z := ρ.val-(u:ℂ)
  let B := 8*C/(2+|ρ.val.im|)^3
  have hB : 0 < B := by dsimp [B]; positivity
  have hre : z.re = 1/2-u := by simp [z,ρ.property.1]
  have hxy (v : ℂ) (hv : v ∈ Metric.ball z (1/8)) : 1/4 ≤ v.re ∧ v.re ≤ 1 ∧
      2+|ρ.val.im| ≤ 2*(2+|v.im|) := by
    have hn := Metric.mem_ball.mp hv
    rw [dist_eq_norm] at hn
    have hx := (Complex.abs_re_le_norm (v-z)).trans_lt hn
    have ht := (Complex.abs_im_le_norm (z-v)).trans_lt ((norm_sub_rev z v).trans_lt hn)
    rw [Complex.sub_re,hre,abs_lt] at hx
    have hi : z.im = ρ.val.im := by simp [z]
    have hp := abs_add_le (z.im-v.im) v.im
    rw [sub_add_cancel,hi] at hp
    rw [Complex.sub_im,hi] at ht
    exact ⟨by linarith [hu.2],by linarith [hu.1],by linarith [abs_nonneg v.im]⟩
  have hb (v : ℂ) (hv : v ∈ Metric.ball z (1/8)) : ‖M v‖ ≤ B := by
    obtain ⟨hl,hh,ht⟩ := hxy v hv
    apply (le_div_iff₀ (by positivity : 0 < (2+|ρ.val.im|)^3)).mpr
    calc
      _ ≤ ‖M v‖ * (2*(2+|v.im|))^3 := by gcongr
      _ = 8*((2+|v.im|)^3 * ‖M v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstrip v hl hh) (by norm_num)
  have hdiff (v : ℂ) (hv : v ∈ Metric.ball z (1/8)) := hA v (show 0 < v.re by linarith [(hxy v hv).1])
  have hd := disk_derivative_bound (by norm_num : (0:ℝ)<1/8) hB
    (fun v hv => (hdiff v hv).differentiableAt.differentiableWithinAt) hb
  have hdd := disk_derivative_bound (by norm_num : (0:ℝ)<(1/8)/2)
    (show 0 < 6*B/(1/8) by positivity)
    (fun v hv => (hdiff v (Metric.ball_subset_ball (by norm_num) hv)).deriv.differentiableAt.differentiableWithinAt) hd
  have htotal : ‖M z‖ + ‖deriv M z‖ + ‖deriv (deriv M) z‖ ≤ 5000*B := by
    linarith [hb z (Metric.mem_ball_self (by norm_num)), hd z (Metric.mem_ball_self (by norm_num)),
      hdd z (Metric.mem_ball_self (by norm_num))]
  exact (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (betaMultiplicity ρ.val : ℝ))).trans_eq (by dsimp [B] <;> ring)


theorem mellin_derivatives_zero_majorant (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let M := mellin (fun t => (kernel.K a r t : ℂ))
    ∃ g : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} → ℝ, Summable g ∧
      ∀ ρ u, u ∈ Icc (0:ℝ) (1/8) →
        (betaMultiplicity ρ.val : ℝ) * (‖M (ρ.val-u)‖ + ‖deriv M (ρ.val-u)‖ +
          ‖deriv (deriv M) (ρ.val-u)‖) ≤ g ρ := by
  obtain ⟨g,hg,h⟩ := mellin_derivatives_zero_majorant_box kernel ha le_rfl (r₁ := r) hr
  exact ⟨g,hg,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

private theorem pointwise_endpoint_integral_bound (M : ℂ → ℂ) {y : ℝ} (hy : 0 < y)
    (g : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} → ℝ)
    (hb : ∀ ρ u, u ∈ Icc (0:ℝ) (1/8) → (betaMultiplicity ρ.val : ℝ) *
      (‖M (ρ.val-u)‖ + ‖deriv M (ρ.val-u)‖ + ‖deriv (deriv M) (ρ.val-u)‖) ≤ g ρ)
    (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) :
      (betaMultiplicity ρ.val : ℝ) * ‖(∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u) : ℂ)*
        deriv (deriv M) (ρ.val-u)) / (y:ℂ)^2‖ ≤ g ρ / y^3 := by
  let E := fun u : ℝ => Real.exp (-y*u)
  have hs : Ioc (0:ℝ) (1/8) ⊆ Ioi 0 := fun _ h => h.1
  have hei : IntegrableOn E (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
  have he : (∫ u in Ioc (0:ℝ) (1/8), E u) ≤ 1/y := by
    apply (setIntegral_mono_set hei (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hs)).trans_eq
    change (∫ u in Ioi (0:ℝ), Real.exp (-y*u)) = 1/y
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hy)]
    simp
  let m : ℝ := betaMultiplicity ρ.val
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (betaMultiplicity_pos_iff ρ.val).mpr ρ.property.2
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/8)) : ‖deriv (deriv M) (ρ.val-u)‖ ≤ g ρ / m := by
    apply (le_div_iff₀ hm).mpr
    have ht := hb ρ u hu
    change m*(_ + _ + _) ≤ _ at ht
    nlinarith only [ht,mul_nonneg hm.le (norm_nonneg (M (ρ.val-u))),mul_nonneg hm.le (norm_nonneg (deriv M (ρ.val-u)))]
  have hpos : 0 ≤ g ρ / m := (norm_nonneg _).trans (hd 0 ⟨le_rfl,by norm_num⟩)
  have hi := (hei.mono_set hs).const_mul (g ρ / m)
  have hr' := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) (1/8)))
    (fun u : ℝ => (E u : ℂ)*deriv (deriv M) (ρ.val-u))
  have hbound : ‖∫ u in Ioc (0:ℝ) (1/8), (E u : ℂ)*deriv (deriv M) (ρ.val-u)‖ ≤ (g ρ / m)*(1/y) := by
    apply hr'.trans
    apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left he hpos
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm (E u)]
      exact mul_le_mul_of_nonneg_right (hd u ⟨hu.1.le,hu.2⟩) (Real.exp_pos _).le
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  change m*(_ / y^2) ≤ _
  calc
    _ ≤ m*(((g ρ / m)*(1/y))/y^2) := by gcongr
    _ = _ := by field_simp [hm.ne',hy.ne'] <;> ring

/-- The second-derivative integral in the endpoint expansion, summed
with the actual zero multiplicities, has a cubic inverse-scale bound. -/
theorem summed_mellin_endpoint_remainder_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      let M := mellin (fun t => (kernel.K a r t : ℂ))
      ∀ y : ℝ, 0 < y →
      (∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}, (betaMultiplicity ρ.val : ℝ) *
        ‖(∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*deriv (deriv M) (ρ.val-u)) / (y:ℂ)^2‖) ≤ C/y^3 := by
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨∑' ρ, g ρ,?_⟩
  intro a hₐ r hᵣ M y hy
  have hb := hbox a hₐ r hᵣ
  have hp := pointwise_endpoint_integral_bound M hy g hb
  have hmajor := hg.div_const (y^3)
  have hsum := Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hp hmajor
  exact (hsum.tsum_le_tsum hp hmajor).trans_eq (tsum_div_const ..)


theorem summed_mellin_endpoint_remainder (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let M := mellin (fun t => (kernel.K a r t : ℂ))
    ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      (∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}, (betaMultiplicity ρ.val : ℝ) *
        ‖(∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*deriv (deriv M) (ρ.val-u)) / (y:ℂ)^2‖) ≤ C/y^3 := by
  obtain ⟨C,h⟩ := summed_mellin_endpoint_remainder_box kernel ha le_rfl (r₁ := r) hr
  exact ⟨C,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

/-- After subtraction of the two oscillatory coefficients the whole
endpoint error is absolutely summable, uniformly on positive parameter boxes. -/
theorem mellin_endpoint_error_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      let M := mellin (fun t => (kernel.K a r t : ℂ))
      ∀ y : ℝ, 1 ≤ y →
        let err := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
          (betaMultiplicity ρ.val : ℝ) * ‖(∫ u in Ioc (0:ℝ) (1/8),
            (Real.exp (-y*u):ℂ)*M (ρ.val-u)) - (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)‖
        Summable err ∧ ∑' ρ, err ρ ≤ C/y^3 := by
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨257*∑' ρ, g ρ,?_⟩
  intro a hₐ r hᵣ M y hy err
  have hy' : 0 < y := by linarith
  have hb := hbox a hₐ r hᵣ
  have hpow : Real.exp (-y*(1/8)) * y^2 ≤ 256 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ y/16)
      (show y/16 ≤ Real.exp (y/16) by linarith [Real.add_one_le_exp (y/16)]) 2
    rw [sq (Real.exp _),← Real.exp_add] at hsq
    rw [show -y*(1/8) = -(y/16+y/16) by ring,Real.exp_neg,← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [hsq]
  have hp (ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}) : err ρ ≤ 257*g ρ/y^3 := by
    let m : ℝ := betaMultiplicity ρ.val
    let v := ρ.val-(1/8:ℂ)
    let W : ℝ := Real.exp (-y*(1/8))
    let T : ℂ := (∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*deriv (deriv M) (ρ.val-u))/(y:ℂ)^2
    have hupper := hb ρ (1/8) ⟨by norm_num,le_rfl⟩
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hupper
    change m*(‖M v‖ + ‖deriv M v‖ + ‖deriv (deriv M) v‖) ≤ g ρ at hupper
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hsum : m*(‖M v‖+‖deriv M v‖) ≤ g ρ := by nlinarith [mul_nonneg hm (norm_nonneg (deriv (deriv M) v))]
    have hgρ : 0 ≤ g ρ := (mul_nonneg hm (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hsum
    have hnorm : ‖M v/y-deriv M v/(y:ℂ)^2‖ ≤ (‖M v‖+‖deriv M v‖)/y := by
      apply (norm_sub_le ..).trans
      rw [norm_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy',add_div]
      gcongr
      nlinarith
    have hbd : m*‖(W:ℂ)*(M v/y-deriv M v/(y:ℂ)^2)‖ ≤ 256*g ρ/y^3 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ m*(W*((‖M v‖+‖deriv M v‖)/y)) := by gcongr
        _ = (W/y)*(m*(‖M v‖+‖deriv M v‖)) := by ring
        _ ≤ (W/y)*g ρ := mul_le_mul_of_nonneg_left hsum (by dsimp [W]; positivity)
        _ ≤ _ := by
          apply (le_div_iff₀ (pow_pos hy' 3)).mpr
          calc
            _ = (W*y^2)*g ρ := by field_simp <;> ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpow hgρ
    have e := shifted_mellin_endpoint kernel (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) hy' ρ.property.1
    change m * ‖_ - _‖ ≤ _
    rw [e]
    change m*‖_ - (W:ℂ)*(M v/y-deriv M v/(y:ℂ)^2) + T - _‖ ≤ _
    rw [show ∀ A B : ℂ, A-B+T-A=T-B by intros <;> ring]
    have hT := pointwise_endpoint_integral_bound M hy' g hb ρ
    change m*‖T‖ ≤ _ at hT
    have hh := mul_le_mul_of_nonneg_left (norm_sub_le T ((W:ℂ)*(M v/y-deriv M v/(y:ℂ)^2))) hm
    rw [mul_add] at hh
    exact hh.trans ((add_le_add hT hbd).trans_eq (by ring))
  have hmajor := (hg.mul_left 257).div_const (y^3)
  have ht := Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hp hmajor
  exact ⟨ht,(ht.tsum_le_tsum hp hmajor).trans_eq (by rw [tsum_div_const,tsum_mul_left])⟩

/-- Restoring the zero phase transfers the endpoint error to the actual
residue integrals, including their minus sign and multiplicities. -/
theorem summed_residue_phase_error_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      let M := mellin (fun t => (kernel.K a r t : ℂ))
      ∀ y : ℝ, 1 ≤ y →
        let err := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
          ‖(∫ u in Ioc (0:ℝ) (1/8), kernelZeroTerm kernel a r u y ρ.val) +
            (betaMultiplicity ρ.val : ℂ)*Complex.exp (ρ.val*y)*
              (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)‖
        Summable err ∧ ∑' ρ, err ρ ≤ Real.exp (y/2)*C/y^3 := by
  obtain ⟨C,hbox⟩ := mellin_endpoint_error_box kernel ha₀ haa (r₁ := r₁) hr₀
  refine ⟨C,?_⟩
  intro a hₐ r hᵣ M y hy err
  let e := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
    (betaMultiplicity ρ.val : ℝ) * ‖(∫ u in Ioc (0:ℝ) (1/8), (Real.exp (-y*u):ℂ)*M (ρ.val-u)) -
      (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)‖
  have he : Summable e ∧ ∑' ρ, e ρ ≤ C/y^3 := hbox a hₐ r hᵣ y hy
  have hp : err = fun ρ => Real.exp (y/2)*e ρ := by
    funext ρ
    have hterm (u : ℝ) : kernelZeroTerm kernel a r u y ρ.val =
        -((betaMultiplicity ρ.val:ℂ)*Complex.exp (ρ.val*y)) *
        ((Real.exp (-y*u):ℂ)*M (ρ.val-u)) := by
      rw [kernelZeroTerm,sub_mul,Complex.exp_sub,Complex.ofReal_exp,Complex.ofReal_mul,
        Complex.ofReal_neg,show -(y:ℂ)*(u:ℂ) = -((u:ℂ)*y) by ring,Complex.exp_neg]
      dsimp only [M]
      ring
    have hn : ‖Complex.exp (ρ.val*y)‖ = Real.exp (y/2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re,ρ.property.1] <;> ring
    dsimp only [err,e]
    simp_rw [hterm]
    rw [integral_const_mul]
    rw [show ∀ A B D : ℂ, -A*B+A*D = -(A*(B-D)) by intros <;> ring]
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_natCast,hn]
    ring
  rw [hp]
  refine ⟨he.1.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left he.2 (Real.exp_pos _).le).trans_eq (by ring)

end FujiiPaper
