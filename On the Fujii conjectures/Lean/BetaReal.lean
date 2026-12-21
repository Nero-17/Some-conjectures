import BetaResidues

open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace FujiiPaper
noncomputable section

private def betaKernel (t : ℝ) : ℝ := Real.exp (-t) / (1 + Real.exp (-t)^2)

private theorem betaKernel_pos (t : ℝ) : 0 < betaKernel t := by unfold betaKernel; positivity

private theorem betaKernel_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℂ) * (Real.exp (-(k:ℝ)*t):ℂ))
      (betaKernel t : ℂ) := by
  let q : ℂ := (Real.exp (-t):ℂ)
  let f := fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℂ) * q^k
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = Real.exp (-t) from Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded (g := fun k : ℕ => ‖q‖^k)
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    intro k
    change ‖χ k * q^k‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have htwo (k : ZMod 4) : ZMod.χ₄ (k+2) = -ZMod.χ₄ k := by
    fin_cases k <;> decide
  have hrec (k : ℕ) : f (k+2) = -(q^2) * f k := by
    simp only [f, Nat.cast_add, Nat.cast_ofNat, htwo, Int.cast_neg, pow_add]
    ring
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : f 1 = q := by simp [f]
  have he := hf.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₁, hrec, tsum_mul_left] at he
  have hden : 1 + q^2 ≠ 0 := by
    change 1 + (↑(Real.exp (-t)):ℂ)^2 ≠ 0
    exact_mod_cast (show (1:ℝ)+Real.exp (-t)^2 ≠ 0 by positivity)
  have hv : (∑' k, f k) = (betaKernel t : ℂ) := by
    unfold betaKernel
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    change _ = q / (1+q^2)
    apply (eq_div_iff hden).2
    linear_combination -he
  rw [← hv]
  convert hf.hasSum using 1
  funext k
  simp only [f, q, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_neg, neg_mul]

private theorem betaKernel_mellin_initial {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => (betaKernel t : ℂ)) s = dirichletBeta s * Complex.Gamma s := by
  let c := fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℂ)
  have hL : LSeriesSummable c s :=
    ZMod.LSeriesSummable_of_one_lt_re (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ)) hs
  have h := power_exponential_dirichlet_mellin c (by simp [c]) zero_lt_one
    (show 0 < s.re by linarith) hL
  rw [dirichletBeta, ZMod.LFunction_eq_LSeries _ hs]
  convert h using 1
  · unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    congr 1
    simpa [c, neg_mul] using (betaKernel_series ht).tsum_eq.symm
  · simp [c]

private theorem betaKernel_mellin_differentiable {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun t => (betaKernel t : ℂ))) s := by
  have hden (t : ℝ) : 1 ≤ 1+Real.exp (-t)^2 := by linarith [sq_nonneg (Real.exp (-t))]
  have hb (t : ℝ) : betaKernel t ≤ Real.exp (-t) := by
    exact div_le_self (Real.exp_pos _).le (hden t)
  apply mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    apply Continuous.continuousOn
    apply Complex.continuous_ofReal.comp
    unfold betaKernel
    exact (Real.continuous_exp.comp continuous_neg).div
      (continuous_const.add ((Real.continuous_exp.comp continuous_neg).pow 2)) (fun t => by positivity)
  · apply isBigO_of_le _
    intro t
    simpa only [Complex.norm_of_nonneg (betaKernel_pos t).le, neg_one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] using hb t
  · apply isBigO_of_le _
    intro t
    have hunit : betaKernel t ≤ 1 := by
      unfold betaKernel
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (Real.exp (-t) - 1/2)]
    simpa only [Complex.norm_of_nonneg (betaKernel_pos t).le, neg_zero, Real.rpow_zero,
      norm_one, one_mul] using hunit

private theorem betaKernel_mellin_right {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => (betaKernel t : ℂ)) s = dirichletBeta s * Complex.Gamma s := by
  let U := {z : ℂ | 0 < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : DifferentiableOn ℂ (mellin (fun t => (betaKernel t : ℂ))) U :=
    fun z hz => (betaKernel_mellin_differentiable hz).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun z => dirichletBeta z * Complex.Gamma z) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (dirichletBeta_entire z).differentiableAt.mul
    apply Complex.differentiableAt_Gamma
    intro j hj
    have he := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.natCast_re] at he
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnear : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hopen) ((convex_Ioi (0:ℝ)).linear_preimage Complex.reLm).isPreconnected
    (by norm_num [U] : (2:ℂ) ∈ U) (hnear.mono (fun z hz => betaKernel_mellin_initial hz)) hs

private theorem beta_real_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t^(s-1) * betaKernel t) (Ioi 0) volume ∧
    0 < ∫ t in Ioi 0, t^(s-1) * betaKernel t ∧
    dirichletBeta (s : ℂ) * Complex.Gamma s =
      ((∫ t in Ioi 0, t^(s-1) * betaKernel t : ℝ) : ℂ) := by
  let f := fun t : ℝ => t ^ (s-1) * betaKernel t
  have hpos {t : ℝ} (ht : 0 < t) : 0 < f t :=
    mul_pos (Real.rpow_pos_of_pos ht _) (betaKernel_pos _)
  have hi : IntegrableOn f (Ioi 0) volume := by
    apply (Real.GammaIntegral_convergent hs).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [f, betaKernel]
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (hpos ht).le]
      dsimp only [f]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      exact div_le_self (Real.exp_pos _).le (by linarith [sq_nonneg (Real.exp (-t))])
  have hp : 0 < ∫ t in Ioi 0, f t := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hi).2
    · have hsub : Ioi 0 ⊆ Function.support f := fun _ ht => (hpos ht).ne'
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      exact isOpen_Ioi.measure_pos volume ⟨(1:ℝ), by norm_num⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos ht).le
  have he : mellin (fun t => (betaKernel t : ℂ)) (s : ℂ) = ((∫ t in Ioi 0, f t):ℝ) := by
    trans ∫ t in Ioi 0, (f t : ℂ)
    swap
    · exact integral_ofReal
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [f, Complex.ofReal_cpow ht.le, Complex.ofReal_sub, smul_eq_mul]
  exact ⟨hi, hp, (betaKernel_mellin_right (by exact hs)).symm.trans he⟩

/-- A lower bound at two for the constant residue in the effective formula. -/
theorem dirichletBeta_two_lower : (8/9:ℝ) ≤ (dirichletBeta 2).re := by
  obtain ⟨hi,_,he⟩ := beta_real_integral (by norm_num : (0:ℝ)<2)
  have hG : Complex.Gamma ((2:ℝ):ℂ) = 1 := by rw [Complex.Gamma_ofReal,Real.Gamma_two]; norm_num
  rw [hG,mul_one] at he
  have hf (r : ℝ) (hr : 0 < r) :
      (∫ t : ℝ in Ioi 0, t*Real.exp (-(r*t))) = (1/r)^2 := by
    simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,Real.Gamma_two,mul_one] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) hr
  have hint (r : ℝ) (hr : 0<r) : IntegrableOn (fun t : ℝ => t*Real.exp (-(r*t))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero; rw [hf r hr]; positivity
  have hb := integral_mono_ae ((hint 1 one_pos).sub (hint 3 (by norm_num))) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0<t)
    change t*Real.exp (-(1*t))-t*Real.exp (-(3*t)) ≤ t^((2:ℝ)-1)*betaKernel t
    rw [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,one_mul,← mul_sub,
      show -(3*t) = -t+-t+-t by ring,Real.exp_add,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ ht.le
    unfold betaKernel
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [pow_pos (Real.exp_pos (-t)) 5])
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hint 1 one_pos) (hint 3 (by norm_num)),hf 1 one_pos,hf 3 (by norm_num)] at hb
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.ofReal_ofNat] at hre
  rw [hre]
  convert hb using 1 <;> norm_num


theorem dirichletBeta_ne_zero_of_real_pos {s : ℝ} (hs : 0 < s) :
    dirichletBeta (s : ℂ) ≠ 0 := by
  obtain ⟨_, hp, he⟩ := beta_real_integral hs
  intro hz
  rw [hz, zero_mul] at he
  exact hp.ne' (Complex.ofReal_eq_zero.mp he.symm)

private theorem betaKernel_bounds {t : ℝ} (ht : 0 < t) :
    Real.exp (-t)/2 ≤ betaKernel t ∧
      betaKernel t ≤ Real.exp (-t)/2 + t * Real.exp (-t) := by
  have hp := Real.exp_pos (-t)
  have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have hex : 1-2*t ≤ Real.exp (-t)^2 := by
    have h := Real.add_one_le_exp (-(t+t))
    rw [neg_add, Real.exp_add] at h
    nlinarith
  unfold betaKernel
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1-Real.exp (-t)^2 by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hle)])]
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hp.le (show 0 ≤ Real.exp (-t)^2 - (1-2*t) by linarith),
      mul_nonneg (mul_nonneg ht.le hp.le) (sq_nonneg (Real.exp (-t)))]

private theorem beta_real_bounds {s : ℝ} (hs : 0 < s) :
    1/2 ≤ (dirichletBeta (s:ℂ)).re ∧ (dirichletBeta (s:ℂ)).re ≤ 1/2+s := by
  obtain ⟨hi, _, he⟩ := beta_real_integral hs
  have h := congrArg Complex.re he
  rw [Complex.Gamma_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re] at h
  let g := fun t : ℝ => Real.exp (-t) * t^(s-1)
  let j := fun t : ℝ => Real.exp (-t) * t^((s+1)-1)
  have hg : IntegrableOn g (Ioi 0) volume := Real.GammaIntegral_convergent hs
  have hj : IntegrableOn j (Ioi 0) volume := Real.GammaIntegral_convergent (by linarith)
  have hlow := integral_mono_ae (hg.const_mul (1/2:ℝ)) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g]
    nlinarith [mul_le_mul_of_nonneg_left (betaKernel_bounds ht).1 (Real.rpow_nonneg ht.le (s-1))])
  have hhigh := integral_mono_ae hi ((hg.const_mul (1/2:ℝ)).add hj) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    change t^(s-1)*betaKernel t ≤ 1/2*g t+j t
    dsimp only [g,j]
    rw [show s+1-1=(s-1)+1 by ring, Real.rpow_add_one ht.ne']
    nlinarith [mul_le_mul_of_nonneg_left (betaKernel_bounds ht).2 (Real.rpow_nonneg ht.le (s-1))])
  rw [integral_const_mul, ← h] at hlow
  simp only [Pi.add_apply] at hhigh
  rw [integral_add (hg.const_mul _) hj, integral_const_mul, ← h] at hhigh
  have eg : ∫ t in Ioi 0, g t = Real.Gamma s := (Real.Gamma_eq_integral hs).symm
  have ej : ∫ t in Ioi 0, j t = s * Real.Gamma s := by
    rw [← Real.Gamma_add_one hs.ne']
    exact (Real.Gamma_eq_integral (by linarith)).symm
  rw [eg] at hlow
  rw [eg, ej, ← add_mul] at hhigh
  exact ⟨le_of_mul_le_mul_right hlow (Real.Gamma_pos_of_pos hs),
    le_of_mul_le_mul_right hhigh (Real.Gamma_pos_of_pos hs)⟩

theorem dirichletBeta_at_zero : dirichletBeta 0 = 1/2 := by
  have hc : ContinuousAt (fun s : ℝ => dirichletBeta (s:ℂ)) 0 :=
    (dirichletBeta_entire 0).continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_zero
  have hr : Tendsto (fun s : ℝ => (dirichletBeta (s:ℂ)).re) (𝓝[>] 0) (𝓝 (1/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun s : ℝ => 1/2+s) (𝓝[>] 0) (𝓝 (1/2)) by
        simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)))
    · filter_upwards [self_mem_nhdsWithin] with s hs using (beta_real_bounds hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (beta_real_bounds hs).2
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, (dirichletBeta (s:ℂ)).im = 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    obtain ⟨_, _, h⟩ := beta_real_integral hs
    have him := congrArg Complex.im h
    rw [Complex.Gamma_ofReal, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, Complex.ofReal_im] at him
    exact (mul_eq_zero.mp him).resolve_right (Real.Gamma_pos_of_pos hs).ne'
  apply Complex.ext
  · simpa using tendsto_nhds_unique
      (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt.tendsto hr
  · simpa using tendsto_nhds_unique
      (Complex.continuous_im.continuousAt.comp hc).continuousWithinAt.tendsto
      ((tendsto_const_nhds (x := (0:ℝ))).congr' (hi.mono (fun _ h => h.symm)))

/-- On the closed positive real axis beta is real and strictly positive. -/
theorem dirichletBeta_nonnegative_axis {x : ℝ} (hx : 0 ≤ x) :
    0 < (dirichletBeta (x:ℂ)).re ∧ (dirichletBeta (x:ℂ)).im = 0 := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [Complex.ofReal_zero,dirichletBeta_at_zero]; norm_num
  obtain ⟨_,_,he⟩ := beta_real_integral h
  have him := congrArg Complex.im he
  rw [Complex.Gamma_ofReal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,Complex.ofReal_im] at him
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (beta_real_bounds h).1,
    (mul_eq_zero.mp him).resolve_right (Real.Gamma_pos_of_pos h).ne'⟩


theorem beta_weighted_origin_limit_of_nonneg {a X u : ℝ} (ha : 0 < a)
    (hX : 0 < X) (hu : 0 ≤ u) :
    Tendsto (fun z : ℂ => z * ((X:ℂ)^z * (Complex.Gamma (z/a)/a) *
      (-deriv dirichletBeta (z+u) / dirichletBeta (z+u)))) (𝓝[≠] 0)
      (𝓝 (-deriv dirichletBeta u / dirichletBeta u)) := by
  apply beta_weighted_origin_limit ha hX
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [Complex.ofReal_zero, dirichletBeta_at_zero]
    norm_num
  · exact dirichletBeta_ne_zero_of_real_pos h

theorem dirichletBeta_zero_im_ne_zero {ρ : ℂ} (hρ : dirichletBeta ρ = 0)
    (hre : 0 < ρ.re) : ρ.im ≠ 0 := by
  intro him
  have he : (ρ.re : ℂ) = ρ := Complex.ext rfl (by simpa using him.symm)
  exact dirichletBeta_ne_zero_of_real_pos hre (he ▸ hρ)

open scoped ComplexConjugate

/-- Conjugation preserves beta zeros in the positive half-plane, by the
Mellin representation with a real density. -/
theorem dirichletBeta_conjugate_zero {z : ℂ} (hz : 0 < z.re) (h : dirichletBeta z = 0) :
  dirichletBeta (star z) = 0 := by
  have he : mellin (fun t => (betaKernel t:ℂ)) (conj z) =
      conj (mellin (fun t => (betaKernel t:ℂ)) z) := by
    unfold mellin
    rw [← integral_conj (𝕜 := ℂ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t:ℂ)^(conj z-1)*(betaKernel t:ℂ) = conj ((t:ℂ)^(z-1)*(betaKernel t:ℂ))
    rw [show conj z-1 = conj (z-1) by simp, Complex.cpow_conj _ _
      (by rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne),map_mul]
    simp
  rw [betaKernel_mellin_right (by simpa using hz),betaKernel_mellin_right hz,h,zero_mul,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (Complex.Gamma_ne_zero_of_re_pos (by simpa using hz))
end
end FujiiPaper
