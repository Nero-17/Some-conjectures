import PhaseRecurrence
import Mathlib.Analysis.Normed.Group.Tannery

open Complex Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- One application of the Gamma recurrence gives a strict loss at each
nonreal point in the right half-plane. -/
theorem gamma_norm_lt_real_of_im_ne_zero {z : ℂ} (hz : 0 < z.re) (hi : z.im ≠ 0) :
    ‖Complex.Gamma z‖ < Real.Gamma z.re := by
  have hshift := gamma_norm_le_real (z := z+1) (by simp; linarith)
  rw [Complex.Gamma_add_one _ (by intro he; simp [he] at hz),norm_mul] at hshift
  simp only [Complex.add_re,Complex.one_re,Real.Gamma_add_one hz.ne'] at hshift
  have hnorm : z.re < ‖z‖ := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_pos_of_ne_zero hi, norm_nonneg z]
  by_contra! hn
  have hh := mul_lt_mul_of_pos_right hnorm (Real.Gamma_pos_of_pos hz)
  linarith [mul_le_mul_of_nonneg_left hn (norm_nonneg z)]

private abbrev BetaZero := {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}

private def gammaRatio (a : ℝ) (ρ : BetaZero) : ℝ :=
  ‖Complex.Gamma (ρ.val/a)/a‖ / (Real.Gamma ((1/2)/a)/a)

private theorem gammaRatio_mem (ρ : BetaZero) {a : ℝ} (ha : 0 < a) :
    0 ≤ gammaRatio a ρ ∧ gammaRatio a ρ < 1 := by
  have hx : 0 < (ρ.val/(a:ℂ)).re := by rw [Complex.div_ofReal_re,ρ.property.1]; positivity
  have ht : (ρ.val/(a:ℂ)).im ≠ 0 := by
    rw [Complex.div_ofReal_im]
    exact div_ne_zero (dirichletBeta_zero_im_ne_zero ρ.property.2 (by rw [ρ.property.1]; norm_num)) ha.ne'
  have hg := gamma_norm_lt_real_of_im_ne_zero hx ht
  rw [Complex.div_ofReal_re,ρ.property.1] at hg
  have hG := Real.Gamma_pos_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) ha)
  dsimp [gammaRatio]
  refine ⟨div_nonneg (norm_nonneg _) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le]
  exact div_lt_div_of_pos_right hg ha

private theorem gammaRatio_summable (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    Summable (fun ρ : BetaZero => (betaMultiplicity ρ.val:ℝ)*gammaRatio a ρ) := by
  have h := (beta_profile_coefficients_summable kernel ha (r := 1) zero_lt_one).div_const
    (Real.Gamma ((1/2)/a)/a)
  apply h.congr
  intro ρ
  rw [norm_mul,Complex.norm_natCast,kernel_mellin_norm_exact kernel ha zero_lt_one
    (show 0 < ρ.val.re by rw [ρ.property.1]; norm_num),Real.rpow_one]
  dsimp [gammaRatio]
  ring

private theorem gammaRatio_sum_tendsto (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => ∑' ρ : BetaZero, (betaMultiplicity ρ.val:ℝ)*(gammaRatio a ρ)^r)
      atTop (𝓝 0) := by
  have hs := gammaRatio_summable kernel ha
  have hp (ρ : BetaZero) : Tendsto (fun r : ℝ => (gammaRatio a ρ)^r) atTop (𝓝 0) := by
    obtain ⟨hn,hl⟩ := gammaRatio_mem ρ ha
    rcases hn.eq_or_lt with he|he
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      simp [← he,hr.ne']
    · simp_rw [Real.rpow_def_of_pos he]
      exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_iff_neg tendsto_id).2 (Real.log_neg he hl))
  have h := tendsto_tsum_of_dominated_convergence (g := fun _ : BetaZero => (0:ℝ)) hs
    (f := fun r : ℝ => fun ρ => (betaMultiplicity ρ.val:ℝ)*(gammaRatio a ρ)^r)
    (fun ρ => by simpa using (hp ρ).const_mul (betaMultiplicity ρ.val:ℝ)) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr ρ
      obtain ⟨hn,hl⟩ := gammaRatio_mem ρ ha
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn _))]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_ge' hn hl.le (by norm_num : (0:ℝ) ≤ 1) hr)
  simpa using h

/-- Dividing the leading profile by its real Mellin mass leaves a function
converging uniformly in the phase variable to the square-prime bias -1/2. -/
theorem large_order_profile_uniform (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    ∀ ε > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ y : ℝ,
      |betaRaceProfile kernel a r y / (Real.Gamma ((1/2)/a)/a)^r + 1/2| < ε := by
  let b := Real.Gamma ((1/2)/a)/a
  have hb : 0 < b := div_pos (Real.Gamma_pos_of_pos (div_pos (by norm_num) ha)) ha
  intro ε hε
  filter_upwards [(gammaRatio_sum_tendsto kernel ha).eventually_lt_const hε,
    eventually_gt_atTop (0:ℝ)] with r herr hr y
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  have hbr := Real.rpow_pos_of_pos hb r
  have hM : M (1/2) = ((b^r:ℝ):ℂ) := by
    obtain ⟨F,_,hf,he⟩ := kernel_mellin_analytic kernel ha hr
    simpa [M,b] using (he ((1/2:ℝ):ℂ) (by norm_num)).symm.trans (hf (1/2) (by norm_num))
  let f := fun ρ : BetaZero => ((betaMultiplicity ρ.val:ℂ)*M ρ.val)*
    Complex.exp (Complex.I*(ρ.val.im*y:ℝ))
  have hn (ρ : BetaZero) : ‖f ρ‖ = ‖(betaMultiplicity ρ.val:ℂ)*M ρ.val‖ := by
    simp [f,Complex.norm_exp,Complex.mul_re]
  have hs : Summable (fun ρ => ‖f ρ‖) := by
    simpa only [hn] using beta_profile_coefficients_summable kernel ha hr
  have hratio (ρ : BetaZero) : ‖f ρ‖ / b^r = (betaMultiplicity ρ.val:ℝ)*(gammaRatio a ρ)^r := by
    rw [hn,norm_mul,Complex.norm_natCast,kernel_mellin_norm_exact kernel ha hr
      (show 0 < ρ.val.re by rw [ρ.property.1]; norm_num)]
    rw [show gammaRatio a ρ = ‖Complex.Gamma (ρ.val/a)/a‖/b from rfl,
      Real.div_rpow (norm_nonneg _) hb.le]
    ring
  have he : betaRaceProfile kernel a r y / b^r + 1/2 = -(∑' ρ, f ρ).re/b^r := by
    change -(M (1/2)/2+∑' ρ, f ρ).re / b^r + 1/2 = _
    rw [hM,Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re]
    field_simp <;> ring
  change |betaRaceProfile kernel a r y / b^r + 1/2| < ε
  rw [he,abs_div,abs_neg,abs_of_pos hbr]
  apply lt_of_le_of_lt _ herr
  calc
    _ ≤ (∑' ρ, ‖f ρ‖)/b^r := div_le_div_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hs)) hbr.le
    _ = _ := by rw [← tsum_div_const]; exact tsum_congr hratio

theorem race_tendsto_atBot_for_large_order (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, Tendsto (race kernel a r) atTop atBot := by
  have h := large_order_profile_uniform kernel ha (1/4) (by norm_num)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r h hr
  let b := (Real.Gamma ((1/2)/a)/a)^r
  have hb : 0 < b := Real.rpow_pos_of_pos
    (div_pos (Real.Gamma_pos_of_pos (div_pos (by norm_num) ha)) ha) _
  apply race_tendsto_atBot_of_profile_margin kernel hRH ha hr (d := b/4) (by positivity)
  intro y
  have hh := (abs_lt.mp (h y)).2
  change betaRaceProfile kernel a r y / b + 1/2 < 1/4 at hh
  have hq : betaRaceProfile kernel a r y / b < -(1/4) := by linarith
  linarith [(div_lt_iff₀ hb).mp hq]

theorem criticalOrder_set_nonempty (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a : ℝ} (ha : 0 < a) :
    Set.Nonempty {r : ℝ | 0 < r ∧ Tendsto (race kernel a r) atTop atBot} :=
  ((eventually_gt_atTop (0:ℝ)).and (race_tendsto_atBot_for_large_order kernel hRH ha)).exists


end
end FujiiPaper
