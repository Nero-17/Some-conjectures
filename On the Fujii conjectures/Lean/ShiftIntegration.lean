import ResidueEndpoint
import DirichletInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex MeasureTheory Set
namespace FujiiPaper

/-- Integration in the shift variable divides every coefficient supported
on integers at least two by its logarithm. -/
theorem integrate_log_shift (c : ℕ → ℂ) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (hc : Summable (fun n => ‖c n‖)) :
    (∫ u in Ioi (0 : ℝ), ∑' n : ℕ, Real.exp (-Real.log n * u) • c n) =
      ∑' n : ℕ, (Real.log n)⁻¹ • c n := by
  let f := fun (n : ℕ) (u : ℝ) => Real.exp (-Real.log n * u) • c n
  have hint (n : ℕ) : IntegrableOn (f n) (Ioi 0) := by
    rcases n with _|(_|n)
    · simp [f,h0]
    · simp [f,h1]
    have hn : 1 < ((n+2 : ℕ) : ℝ) := by norm_cast; omega
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos hn)) 0).smul_const _
  have term (n : ℕ) : (∫ u in Ioi 0, f n u) = (Real.log n)⁻¹ • c n := by
    rcases n with _|(_|n)
    · simp [f,h0]
    · simp [f,h1]
    have hn : 1 < ((n+2 : ℕ) : ℝ) := by norm_cast; omega
    change (∫ u in Ioi 0, Real.exp (-Real.log ((n+2:ℕ):ℝ) * u) • c (n+2)) = _
    rw [integral_smul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos hn))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
  have hsum : Summable (fun n => ∫ u in Ioi 0, ‖f n u‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (hc.mul_left (Real.log 2)⁻¹)
    intro n
    rcases n with _|(_|n)
    · simp [f,h0]
    · simp [f,h1]
    have hn : 1 < ((n+2 : ℕ) : ℝ) := by norm_cast; omega
    have hlog : Real.log 2 ≤ Real.log ((n+2 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_cast; omega)
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), integral_mul_const]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos hn))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le (Real.log_pos (by norm_num)) hlog) (norm_nonneg _)
  exact ((integral_tsum_of_summable_integral_norm hint hsum).symm).trans (tsum_congr term)

/-- The initial contour for the smoothed prime-power sum weighted by
the reciprocal logarithm, obtained by integrating the shift. -/
theorem integrated_prime_power_inversion (kernel : MellinFamily) {a r : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), (1/(2*Real.pi) : ℝ) •
      ∫ t : ℝ, shiftedKernelIntegrand kernel a r u y (2+t*I)) =
    ∑' n : ℕ, (Real.log n)⁻¹ • (((ZMod.χ₄ (n : ZMod 4) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ)) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let c := fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  let d := fun n : ℕ => c n * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ)
  have hc : LSeriesSummable c (2:ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have hd : Summable (fun n => ‖d n‖) :=
    (dirichlet_kernel_inversion_absolute kernel c (by simp [c]) (σ := 2) y ha hr (by norm_num) (by simpa using hc)).1
  apply Eq.trans _ (integrate_log_shift d (by simp [d,c]) (by simp [d,c]) hd)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [← shifted_prime_power_inversion kernel y ha hr (le_of_lt hu)]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl|hn
  · simp [d,c]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : (n:ℂ)^(-(u:ℂ)) = (Real.exp (-Real.log n * u) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_log hpos.le]
    simp only [Complex.ofReal_natCast]
    congr 1
    ring
  rw [hp,Complex.real_smul]
  change _ = _ * (((ZMod.χ₄ (n : ZMod 4) : ℂ) * _) * _)
  ring

/-- Beyond shift two the vertical integral of the absolute value has an
exponentially integrable majorant uniform in the scale parameter. -/
theorem vertical_shift_tail_bound_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ x : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ u y : ℝ, 2 ≤ u →
      (∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖) ≤
        B * (2:ℝ)^(-u) * Real.exp (x*y) := by
  obtain ⟨K,hK,hw⟩ := kernel_vertical_weight_box kernel ha₀ haa (r₁ := r₁) hr₀ hx
  obtain ⟨C,hC,hβ⟩ := beta_shifted_log_derivative_decay
  let J := ∫ t : ℝ, (1+t^2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨C*(K*J),by positivity,?_⟩
  intro a hₐ r hᵣ u y hu
  have ha := ha₀.trans_le hₐ.1
  have hr := hr₀.trans_le hᵣ.1
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) ((x:ℂ)+t*I)
  have hi : Integrable M := kernel_vertical_integrable kernel ha hr hx
  have hmass : (∫ t : ℝ, ‖M t‖) ≤ K*J := by
    calc
      _ ≤ ∫ t : ℝ, K*(1+t^2)⁻¹ := by
        apply integral_mono hi.norm (integrable_inv_one_add_sq.const_mul K)
        intro t
        change ‖M t‖ ≤ K*(1+t^2)⁻¹
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
        have h := hw a hₐ r hᵣ t
        rw [Complex.mk_eq_add_mul_I] at h
        change (1+t^2)*(2+|t|)*‖M t‖ ≤ K at h
        calc
          _ = (1+t^2)*1*‖M t‖ := by ring
          _ ≤ (1+t^2)*(2+|t|)*‖M t‖ := by gcongr; linarith [abs_nonneg t]
          _ ≤ _ := h
      _ = _ := integral_const_mul _ _
  have hp (t : ℝ) : ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖ ≤
      (C*(2:ℝ)^(-u)*Real.exp (x*y))*‖M t‖ := by
    have hre : ((x:ℂ)+t*I).re = x := by simp [Complex.mul_re]
    have hb := hβ ((x:ℂ)+t*I) u (hre.ge.trans' hx.le) hu
    rw [neg_div,norm_neg] at hb
    simp only [shiftedKernelIntegrand,norm_mul,norm_neg,Complex.norm_exp,
      Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
    change ‖deriv dirichletBeta _ / dirichletBeta _‖ * ‖M t‖ * Real.exp _ ≤ _
    calc
      _ ≤ (C*(2:ℝ)^(-u))*‖M t‖*Real.exp _ := by gcongr
      _ = _ := by simp [Complex.add_re,Complex.mul_re]; ring
  calc
    _ ≤ ∫ t : ℝ, (C*(2:ℝ)^(-u)*Real.exp (x*y))*‖M t‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hi.norm.const_mul _) (Filter.Eventually.of_forall hp)
    _ ≤ (C*(2:ℝ)^(-u)*Real.exp (x*y))*(K*J) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

theorem vertical_shift_tail_bound (kernel : MellinFamily) {a r x : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u y : ℝ, 2 ≤ u →
      (∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖) ≤
        B * (2:ℝ)^(-u) * Real.exp (x*y) := by
  obtain ⟨B,hB,h⟩ := vertical_shift_tail_bound_box kernel ha le_rfl (r₁ := r) hr hx
  exact ⟨B,hB,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

private theorem shifted_joint_measurable (kernel : MellinFamily) {a r x : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    Measurable (fun p : ℝ × ℝ => shiftedKernelIntegrand kernel a r p.1 y ((x:ℂ)+p.2*I)) := by
  let z := fun t : ℝ => (x:ℂ)+t*I
  have hpos (t : ℝ) : 0 < (z t).re := by simpa [z,Complex.mul_re] using hx
  obtain ⟨F,hF,_,hM⟩ := kernel_mellin_analytic kernel ha hr
  have hcont : Continuous (fun t => F (z t)) := continuous_iff_continuousAt.mpr fun t =>
    (hF _ (hpos t)).continuousAt.comp (f := z) (by dsimp [z]; fun_prop)
  have hβ : Continuous dirichletBeta := continuous_iff_continuousAt.mpr fun t => (dirichletBeta_entire t).continuousAt
  have hβ' : Continuous (deriv dirichletBeta) := continuous_iff_continuousAt.mpr fun t => (dirichletBeta_entire t).deriv.continuousAt
  change Measurable (fun p : ℝ × ℝ => shiftedKernelIntegrand kernel a r p.1 y (z p.2))
  simp only [shiftedKernelIntegrand, ← hM _ (hpos _),logDeriv,Pi.div_apply]
  have hz : Measurable (fun p : ℝ × ℝ => z p.2 + (p.1:ℂ)) := by dsimp [z]; fun_prop
  have hmell : Measurable (fun p : ℝ × ℝ => F (z p.2)) := hcont.measurable.comp measurable_snd
  exact ((((hβ'.measurable.comp hz).div (hβ.measurable.comp hz)).mul hmell).neg.mul
    (show Measurable (fun p : ℝ × ℝ => Complex.exp (z p.2 * y)) by dsimp [z]; fun_prop))

private theorem vertical_mass_measurable (kernel : MellinFamily) {a r x : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    Measurable (fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖) := by
  exact ((shifted_joint_measurable kernel y ha hr hx).norm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Absolute contour remainder integrated over a separated shift interval. -/
theorem compact_vertical_shift_bound_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ x d l h : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) (hd : 0 < d)
    (hlh : l ≤ h) (hsep : ∀ u ∈ Ioc l h, 1/4 ≤ x+u ∧ d ≤ |x+u-1/2|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ,
      let mass := fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖
      IntegrableOn mass (Ioc l h) ∧ (∫ u in Ioc l h, mass u) ≤ B*Real.exp (x*y) := by
  obtain ⟨A,hA,hb⟩ := shiftedKernel_uniform_height_bound_box kernel hRH ha₀ haa (r₁ := r₁) hr₀ hx hd
  let J := ∫ t : ℝ, (1+t^2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hh : 0 ≤ h-l := sub_nonneg.mpr hlh
  refine ⟨(h-l)*A*J,by positivity,?_⟩
  intro a hₐ r hᵣ y mass
  have ha := ha₀.trans_le hₐ.1
  have hr := hr₀.trans_le hᵣ.1
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioc l h), mass u ≤ (A*Real.exp (x*y))*J := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hv := (integrable_inv_one_add_sq.const_mul (A*Real.exp (x*y)))
    calc
      _ ≤ ∫ t : ℝ, (A*Real.exp (x*y))*(1+t^2)⁻¹ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hv
          (Filter.Eventually.of_forall fun t => hb a hₐ r hᵣ u y t (hsep u hu).1 (hsep u hu).2)
      _ = _ := integral_const_mul _ _
  have hconst : IntegrableOn (fun _ : ℝ => (A*Real.exp (x*y))*J) (Ioc l h) := integrableOn_const (by simp)
  have hi : IntegrableOn mass (Ioc l h) := hconst.mono' (vertical_mass_measurable kernel y ha hr hx).aestronglyMeasurable (by
    filter_upwards [hpoint] with u hu
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mass u from integral_nonneg fun _ => norm_nonneg _)])
  refine ⟨hi,(integral_mono_ae hi hconst hpoint).trans_eq ?_⟩
  simp [MeasureTheory.integral_const,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlh)]
  rw [max_eq_left hh]
  ring

theorem compact_vertical_shift_bound (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r x d l h : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) (hd : 0 < d)
    (hlh : l ≤ h) (hsep : ∀ u ∈ Ioc l h, 1/4 ≤ x+u ∧ d ≤ |x+u-1/2|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
      let mass := fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖
      IntegrableOn mass (Ioc l h) ∧ (∫ u in Ioc l h, mass u) ≤ B*Real.exp (x*y) := by
  obtain ⟨B,hB,h⟩ := compact_vertical_shift_bound_box kernel hRH ha le_rfl (r₁ := r) hr hx hd hlh hsep
  exact ⟨B,hB,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

/-- Both compact pieces of the shifted contours used in the prime race. -/
theorem prime_race_compact_remainders_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 ≤ y →
      (∫ u in Ioc (0:ℝ) (1/8), ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y (1/4+t*I)‖) +
      (∫ u in Ioc (1/8:ℝ) 2, ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y (7/16+t*I)‖) ≤
      B * Real.exp (7/16*y) := by
  obtain ⟨A,hA,ha'⟩ := compact_vertical_shift_bound_box kernel hRH ha₀ haa (r₁ := r₁) hr₀ (x := 1/4) (d := 1/8)
    (l := 0) (h := 1/8) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      have := hu.2
      rw [abs_of_nonpos (by linarith : 1/4+u-1/2 ≤ 0)]
      constructor <;> linarith)
  obtain ⟨C,hC,hc'⟩ := compact_vertical_shift_bound_box kernel hRH ha₀ haa (r₁ := r₁) hr₀ (x := 7/16) (d := 1/16)
    (l := 1/8) (h := 2) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      rw [abs_of_nonneg (by linarith : 0 ≤ 7/16+u-1/2)]
      constructor <;> linarith)
  refine ⟨A+C,add_nonneg hA hC, fun a hₐ r hᵣ y hy => ?_⟩
  have h := add_le_add (ha' a hₐ r hᵣ y).2 (hc' a hₐ r hᵣ y).2
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  apply h.trans
  rw [add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) hy)) hA) _

theorem prime_race_compact_remainders (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 ≤ y →
      (∫ u in Ioc (0:ℝ) (1/8), ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y (1/4+t*I)‖) +
      (∫ u in Ioc (1/8:ℝ) 2, ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y (7/16+t*I)‖) ≤
      B * Real.exp (7/16*y) := by
  obtain ⟨B,hB,h⟩ := prime_race_compact_remainders_box kernel hRH ha le_rfl (r₁ := r) hr 
  exact ⟨B,hB,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

/-- Quantitative absolute convergence of the entire large-shift tail,
with a constant independent of the cutoff and the logarithmic scale. -/
theorem integrated_vertical_shift_tail_bound_box (kernel : MellinFamily) {a₀ a₁ r₀ r₁ x : ℝ}
    (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ U y : ℝ, 2 ≤ U →
      let mass := fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖
      IntegrableOn mass (Ioi U) ∧
      (∫ u in Ioi U, mass u) ≤ B * Real.exp (x*y) * (2:ℝ)^(-U) / Real.log 2 := by
  obtain ⟨B,hB,hbound⟩ := vertical_shift_tail_bound_box kernel ha₀ haa (r₁ := r₁) hr₀ hx
  refine ⟨B,hB,?_⟩
  intro a hₐ r hᵣ U y hU mass
  have ha := ha₀.trans_le hₐ.1
  have hr := hr₀.trans_le hᵣ.1
  have hm := vertical_mass_measurable kernel y ha hr hx
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (u : ℝ) : (2:ℝ)^(-u) = Real.exp (-Real.log 2 * u) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have hmajor := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) U).const_mul (B*Real.exp (x*y))
  have hb : ∀ᵐ u ∂volume.restrict (Ioi U), mass u ≤ B*Real.exp (x*y)*Real.exp (-Real.log 2*u) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    simpa only [he, mul_right_comm] using hbound a hₐ r hᵣ u y (hU.trans (le_of_lt hu))
  have hi : IntegrableOn mass (Ioi U) := hmajor.mono' hm.aestronglyMeasurable (by
    filter_upwards [hb] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ mass u from integral_nonneg fun _ => norm_nonneg _ )])
  refine ⟨hi,(integral_mono_ae hi hmajor hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hl),he]
  ring

theorem integrated_vertical_shift_tail_bound (kernel : MellinFamily) {a r x : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U y : ℝ, 2 ≤ U →
      let mass := fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖
      IntegrableOn mass (Ioi U) ∧
      (∫ u in Ioi U, mass u) ≤ B * Real.exp (x*y) * (2:ℝ)^(-U) / Real.log 2 := by
  obtain ⟨B,hB,h⟩ := integrated_vertical_shift_tail_bound_box kernel ha le_rfl (r₁ := r) hr hx
  exact ⟨B,hB,h a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩⟩

/-- The vertical integral without its Mellin inversion factor. -/
noncomputable def shiftedVertical (kernel : MellinFamily) (a r x y u : ℝ) : ℂ :=
  ∫ t : ℝ, shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)

private theorem shiftedVertical_integrableOn (kernel : MellinFamily) {a r x : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) {s : Set ℝ}
    (h : IntegrableOn (fun u : ℝ => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖) s) :
    IntegrableOn (shiftedVertical kernel a r x y) s := by
  apply h.mono' ((shifted_joint_measurable kernel y ha hr hx).stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _ => norm_integral_le_integral_norm _

private theorem initial_vertical_integrable (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (y : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (shiftedVertical kernel a r 2 y) (Ioi 0) := by
  obtain ⟨_,_,h⟩ := compact_vertical_shift_bound kernel hRH ha hr (x := 2) (d := 1)
    (l := 0) (h := 2) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      rw [abs_of_nonneg (by linarith : 0 ≤ 2+u-1/2)]
      constructor <;> linarith)
  obtain ⟨_,_,ht⟩ := integrated_vertical_shift_tail_bound kernel ha hr (x := 2) (by norm_num)
  have hU : Ioc (0:ℝ) 2 ∪ Ioi 2 = Ioi 0 := by
    ext u
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · linarith
    · intro hu
      exact (le_or_gt u _).imp (fun h => ⟨hu,h⟩) id
  rw [← hU]
  exact (shiftedVertical_integrableOn kernel y ha hr (by norm_num) (h y).1).union
    (shiftedVertical_integrableOn kernel y ha hr (by norm_num) (ht 2 y le_rfl).1)

/-- Exact integrated contour shift for the prime powers. The residue term
uses the sign and multiplicities of the logarithmic derivative. -/
theorem integrated_prime_power_shift (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 ≤ y) :
    let V := fun x => shiftedVertical kernel a r x y
    let R := fun u : ℝ => ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
      kernelZeroTerm kernel a r u y ρ
    ∑' n : ℕ, (Real.log n)⁻¹ • (((ZMod.χ₄ (n : ZMod 4) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ)) =
      (∫ u in Ioc 0 (1/8), R u) + (1/(2*Real.pi) : ℝ) •
        ((∫ u in Ioc 0 (1/8), V (1/4) u) + ∫ u in Ioi (1/8), V (7/16) u) := by
  intro V R
  have hsmall (u : ℝ) (hu : u ∈ Ioc 0 (1/8)) :
      V 2 u = V (1/4) u + (2*Real.pi:ℝ) • R u := by
    have h := small_shift_integral_eq_tsum kernel hRH ha hr hu.1.le hu.2 hy
    have he : I * V 2 u - I * V (1/4) u = (2*(Real.pi:ℂ)*I)*R u := by
      simpa only [V,shiftedVertical,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using h
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination he
  have hlarge (u : ℝ) (hu : u ∈ Ioi (1/8)) : V 2 u = V (7/16) u := by
    simpa only [V,shiftedVertical,Complex.ofReal_div,Complex.ofReal_ofNat] using large_shift_integral_eq kernel hRH ha hr (le_of_lt hu) hy
  have hi := initial_vertical_integrable kernel hRH y ha hr
  have hi₁ : IntegrableOn (V 2) (Ioc 0 (1/8)) := hi.mono_set (fun _ h => h.1)
  have hi₂ : IntegrableOn (V 2) (Ioi (1/8)) := hi.mono_set (fun u h => lt_trans (by norm_num : (0:ℝ)<1/8) h)
  obtain ⟨_,_,h⟩ := compact_vertical_shift_bound kernel hRH ha hr (x := 1/4) (d := 1/8)
    (l := 0) (h := 1/8) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      have := hu.2
      rw [abs_of_nonpos (by linarith : 1/4+u-1/2 ≤ 0)]
      constructor <;> linarith)
  have hv : IntegrableOn (V (1/4)) (Ioc 0 (1/8)) :=
    shiftedVertical_integrableOn kernel y ha hr (by norm_num) (h y).1
  have hd : (fun u => V 2 u - V (1/4) u) =ᵐ[volume.restrict (Ioc 0 (1/8))] (fun u => (2*Real.pi:ℝ) • R u) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    rw [hsmall u hu,add_sub_cancel_left]
  have e := integral_congr_ae hd
  rw [integral_sub hi₁ hv,integral_smul] at e
  have hsplit : Ioc (0:ℝ) (1/8) ∪ Ioi (1/8) = Ioi 0 := by
    ext u
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · linarith
    · intro hu
      exact (le_or_gt u _).imp (fun h => ⟨hu,h⟩) id
  have hdis : Disjoint (Ioc (0:ℝ) (1/8)) (Ioi (1/8)) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  rw [← integrated_prime_power_inversion kernel y ha hr,integral_smul]
  change (1/(2*Real.pi) : ℝ) • (∫ u in Ioi 0, V 2 u) = _
  rw [← hsplit,setIntegral_union hdis measurableSet_Ioi hi₁ hi₂]
  have el := integral_congr_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hlarge)
  rw [el, sub_eq_iff_eq_add.mp e]
  simp only [smul_add,smul_smul,one_div,inv_mul_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0),one_smul]
  abel

/-- Uniform bound for the sum of the two full complex contour remainders
in the integrated prime-power identity. -/
theorem full_vertical_remainder_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 ≤ y →
      ‖(∫ u in Ioc (0:ℝ) (1/8), shiftedVertical kernel a r (1/4) y u) +
        ∫ u in Ioi (1/8:ℝ), shiftedVertical kernel a r (7/16) y u‖ ≤ C*Real.exp (7/16*y) := by
  obtain ⟨A,hA,hc⟩ := prime_race_compact_remainders_box kernel hRH ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨B,hB,ht⟩ := integrated_vertical_shift_tail_bound_box kernel ha₀ haa (r₁ := r₁) hr₀ (x := 7/16) (by norm_num)
  obtain ⟨_,_,hm⟩ := compact_vertical_shift_bound_box kernel hRH ha₀ haa (r₁ := r₁) hr₀ (x := 7/16) (d := 1/16)
    (l := 1/8) (h := 2) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      rw [abs_of_nonneg (by linarith : 0 ≤ 7/16+u-1/2)]
      constructor <;> linarith)
  obtain ⟨_,_,hs⟩ := compact_vertical_shift_bound_box kernel hRH ha₀ haa (r₁ := r₁) hr₀ (x := 1/4) (d := 1/8)
    (l := 0) (h := 1/8) (by norm_num) (by norm_num) (by norm_num) (by
      intro u hu
      have := hu.1
      have := hu.2
      rw [abs_of_nonpos (by linarith : 1/4+u-1/2 ≤ 0)]
      constructor <;> linarith)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A+B*(2:ℝ)^(-(2:ℝ))/Real.log 2,by positivity,?_⟩
  intro a hₐ r hᵣ y hy
  let mass := fun (x u : ℝ) => ∫ t : ℝ, ‖shiftedKernelIntegrand kernel a r u y ((x:ℂ)+t*I)‖
  have htail := ht a hₐ r hᵣ 2 y le_rfl
  have split : Ioc (1/8:ℝ) 2 ∪ Ioi 2 = Ioi (1/8) := by
    ext u
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · linarith
    · intro hu
      exact (le_or_gt u _).imp (fun h => ⟨hu,h⟩) id
  have hdis : Disjoint (Ioc (1/8:ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'
  have hmid : IntegrableOn (mass (7/16)) (Ioc (1/8) 2) := (hm a hₐ r hᵣ y).1
  have hlarge : IntegrableOn (mass (7/16)) (Ioi (1/8)) := split ▸ hmid.union htail.1
  have bound (x : ℝ) (S : Set ℝ) (hi : IntegrableOn (mass x) S) :
      ‖∫ u in S, shiftedVertical kernel a r x y u‖ ≤ ∫ u in S, mass x u := by
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
      (Filter.Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
  have h := (norm_add_le ..).trans (add_le_add (bound (1/4) _ (hs a hₐ r hᵣ y).1) (bound (7/16) _ hlarge))
  apply h.trans
  rw [← split,setIntegral_union hdis measurableSet_Ioi hmid htail.1,← add_assoc]
  have hc' := hc a hₐ r hᵣ y hy
  simp only [mass,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at *
  exact (add_le_add hc' htail.2).trans_eq (by ring)

/-- The two-term explicit formula for the logarithmically weighted
prime-power sum, uniformly on every positive rectangular parameter set. -/
theorem prime_power_two_terms_box (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a₁) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      let M := mellin (fun t => (kernel.K a r t : ℂ))
      ∀ y : ℝ, 1 ≤ y →
        ‖(∑' n : ℕ, (Real.log n)⁻¹ • (((ZMod.χ₄ (n : ZMod 4) : ℂ) *
          (ArithmeticFunction.vonMangoldt n : ℂ)) * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ))) +
          ∑' ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0},
            (betaMultiplicity ρ.val : ℂ)*Complex.exp (ρ.val*y)*
            (M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)‖ ≤ C*Real.exp (y/2)/y^3 := by
  obtain ⟨A,he⟩ := summed_residue_phase_error_box kernel ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨B,hB,hv⟩ := full_vertical_remainder_box kernel hRH ha₀ haa (r₁ := r₁) hr₀
  obtain ⟨g,hg,hgbox⟩ := mellin_derivatives_zero_majorant_box kernel ha₀ haa (r₁ := r₁) hr₀
  let k : ℝ := 1/(2*Real.pi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨A+k*B*48^3,?_⟩
  intro a hₐ r hᵣ M y hy
  have hy' : 0 < y := by linarith
  let main := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
    (betaMultiplicity ρ.val : ℂ)*Complex.exp (ρ.val*y)*(M ρ.val/y-deriv M ρ.val/(y:ℂ)^2)
  let res := fun ρ : {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0} =>
    ∫ u in Ioc (0:ℝ) (1/8), kernelZeroTerm kernel a r u y ρ.val
  let V := fun x => shiftedVertical kernel a r x y
  let side := (∫ u in Ioc (0:ℝ) (1/8), V (1/4) u) + ∫ u in Ioi (1/8:ℝ), V (7/16) u
  have herr : Summable (fun ρ => ‖res ρ + main ρ‖) ∧
      ∑' ρ, ‖res ρ + main ρ‖ ≤ Real.exp (y/2)*A/y^3 := he a hₐ r hᵣ y hy
  have hmain : Summable main := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hg.mul_left (Real.exp (y/2)))
    intro ρ
    have h := hgbox a hₐ r hᵣ ρ 0 ⟨le_rfl,by norm_num⟩
    simp only [Complex.ofReal_zero,sub_zero] at h
    dsimp only [main]
    rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_exp,
      show (ρ.val*(y:ℂ)).re = y/2 by simp [Complex.mul_re,ρ.property.1]; ring]
    have hn : ‖M ρ.val/y-deriv M ρ.val/(y:ℂ)^2‖ ≤ ‖M ρ.val‖+‖deriv M ρ.val‖ := by
      apply (norm_sub_le ..).trans
      rw [norm_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy']
      exact add_le_add (div_le_self (norm_nonneg _) hy) (div_le_self (norm_nonneg _) (by nlinarith))
    calc
      _ ≤ (betaMultiplicity ρ.val : ℝ)*Real.exp (y/2)*(‖M ρ.val‖+‖deriv M ρ.val‖+‖deriv (deriv M) ρ.val‖) := by
        gcongr; exact hn.trans (le_add_of_nonneg_right (norm_nonneg _))
      _ ≤ _ := by rw [mul_right_comm,mul_comm _ (Real.exp _)]; exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hrm := Summable.of_norm herr.1
  have hres : Summable res := (hrm.sub hmain).congr fun ρ => add_sub_cancel_right .. 
  have hside : ‖side‖ ≤ B*Real.exp (7/16*y) := hv a hₐ r hᵣ y hy'.le
  have hcomp : Real.exp (7/16*y)*y^3 ≤ 48^3*Real.exp (y/2) := by
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ y/48)
      (show y/48 ≤ Real.exp (y/48) by linarith [Real.add_one_le_exp (y/48)]) 3
    rw [show Real.exp (y/48)^3 = Real.exp ((y/48+y/48)+y/48) by rw [Real.exp_add,Real.exp_add]; ring] at h₃
    have hh : y^3 ≤ 48^3*Real.exp ((y/48+y/48)+y/48) := by linarith
    calc
      _ ≤ Real.exp (7/16*y)*(48^3*Real.exp ((y/48+y/48)+y/48)) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  rw [integrated_prime_power_shift kernel hRH (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) hy'.le,
    integral_zero_series_eq kernel (ha₀.trans_le hₐ.1) (hr₀.trans_le hᵣ.1) hy'.le]
  change ‖(∑' ρ, res ρ) + k • side + ∑' ρ, main ρ‖ ≤ _
  rw [add_right_comm,← hres.tsum_add hmain]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
  have h₁ := (norm_tsum_le_tsum_norm herr.1).trans herr.2
  have h₂ := mul_le_mul_of_nonneg_left hside hk
  calc
    _ ≤ Real.exp (y/2)*A/y^3 + k*(B*Real.exp (7/16*y)) := add_le_add h₁ h₂
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hy' 3)).mpr
      calc
        _ = Real.exp (y/2)*A+(k*B)*(Real.exp (7/16*y)*y^3) := by field_simp <;> ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hcomp (mul_nonneg hk hB)]

end FujiiPaper
