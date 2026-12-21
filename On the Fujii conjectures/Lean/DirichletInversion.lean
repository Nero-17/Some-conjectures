import KernelInversion
import InfiniteShift

open Complex MeasureTheory
namespace FujiiPaper

/-- Invert an absolutely convergent Dirichlet series against the actual
Mellin kernel, with all interchanges on the initial line justified. -/
theorem dirichlet_kernel_inversion_absolute (kernel : MellinFamily) (c : ℕ → ℂ) (h0 : c 0 = 0)
    {a r σ : ℝ} (y : ℝ) (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ)
    (hc : LSeriesSummable c (σ : ℂ)) :
    Summable (fun n : ℕ => ‖c n * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ)‖) ∧
    ∑' n : ℕ, c n * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ) =
      (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, LSeries c ((σ:ℂ)+t*I) *
        mellin (fun v => (kernel.K a r v : ℂ)) ((σ:ℂ)+t*I) * Complex.exp (((σ:ℂ)+t*I)*y) := by
  let s := fun t : ℝ => (σ:ℂ)+t*I
  let M := fun t : ℝ => mellin (fun v => (kernel.K a r v : ℂ)) (s t)
  let f := fun n t => LSeries.term c (s t) n * M t * Complex.exp (s t*y)
  have hi : Integrable M := kernel_vertical_integrable kernel ha hr hσ
  have hre (t : ℝ) : (s t).re = σ := by simp [s,Complex.mul_re]
  have hn (n : ℕ) (t : ℝ) : ‖f n t‖ = (‖LSeries.term c (σ:ℂ) n‖ * Real.exp (σ*y))*‖M t‖ := by
    simp only [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,LSeries.norm_term_eq,hre]
    ring
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) := by
    by_cases h : n = 0
    · subst n; simp [f]; exact aestronglyMeasurable_const
    · have ht : Measurable (fun t : ℝ => LSeries.term c (s t) n) := by
        simp only [LSeries.term_of_ne_zero h,s]
        fun_prop
      exact (ht.aestronglyMeasurable.mul hi.aestronglyMeasurable).mul ((show Continuous (fun t : ℝ => Complex.exp (s t*y)) by dsimp [s]; fun_prop).aestronglyMeasurable)
  have hint (n : ℕ) : Integrable (f n) := by
    apply (hi.norm.const_mul (‖LSeries.term c (σ:ℂ) n‖*Real.exp (σ*y))).mono' (hmeas n)
    exact Filter.Eventually.of_forall (fun t => (hn n t).le)
  have hsum : Summable (fun n => ∫ t : ℝ, ‖f n t‖) := by
    apply ((hc.norm.mul_right (Real.exp (σ*y))).mul_right (∫ t, ‖M t‖)).congr
    intro n
    simp only [hn,integral_const_mul]
  have term (n : ℕ) : c n * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ) =
      (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, f n t := by
    rcases eq_or_ne n 0 with rfl|hne
    · simp [h0,f]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hne
    rw [kernel_scaled_inversion kernel (σ := σ) y ha hr hσ (by positivity : 0 < (n:ℝ)),
      mul_smul_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    simp only [f,M,s,LSeries.term_of_ne_zero hne,Complex.cpow_neg,Complex.ofReal_natCast,div_eq_mul_inv]
    ring
  constructor
  · apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hsum.mul_left ‖(1/(2*Real.pi) : ℝ)‖)
    intro n
    rw [term n, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  rw [tsum_congr term]
  simp only [Complex.real_smul,smul_eq_mul,tsum_mul_left]
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [f,tsum_mul_right,LSeries,M,s]

theorem dirichlet_kernel_inversion (kernel : MellinFamily) (c : ℕ → ℂ) (h0 : c 0 = 0)
    {a r σ : ℝ} (y : ℝ) (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ)
    (hc : LSeriesSummable c (σ : ℂ)) :
    ∑' n : ℕ, c n * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ) =
      (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, LSeries c ((σ:ℂ)+t*I) *
        mellin (fun v => (kernel.K a r v : ℂ)) ((σ:ℂ)+t*I) * Complex.exp (((σ:ℂ)+t*I)*y) :=
  (dirichlet_kernel_inversion_absolute kernel c h0 y ha hr hσ hc).2

/-- Initial contour identity for the shifted mod-four prime-power sum
with arbitrary positive Mellin order. -/
theorem shifted_prime_power_inversion (kernel : MellinFamily) {a r u : ℝ} (y : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) :
    ∑' n : ℕ, ((ZMod.χ₄ (n : ZMod 4) : ℂ)*(ArithmeticFunction.vonMangoldt n : ℂ)*
      (n:ℂ)^(-(u:ℂ))) * (kernel.K a r ((n:ℝ)*Real.exp (-y)) : ℂ) =
      (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, shiftedKernelIntegrand kernel a r u y (2+t*I) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let c := fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  let d := fun n : ℕ => c n*(n:ℂ)^(-(u:ℂ))
  have he (s : ℂ) (n : ℕ) : LSeries.term d s n = LSeries.term c (s+u) n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    dsimp only [d]
    rw [Complex.cpow_neg,Complex.cpow_add _ _ hn']
    ring
  have hp (t : ℝ) : 1 < ((2+(t:ℂ)*I)+(u:ℂ)).re := by simp [Complex.mul_re]; linarith
  have hline : 1 < ((2:ℂ)+(u:ℂ)).re := by simp; linarith
  have hc : LSeriesSummable c ((2:ℂ)+u) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hline
  have hd : LSeriesSummable d (2:ℂ) := hc.congr (fun n => (he 2 n).symm)
  have h := dirichlet_kernel_inversion kernel d (by simp [d,c]) (σ := 2) y ha hr (by norm_num) (by simpa using hd)
  apply h.trans
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [Complex.ofReal_ofNat]
  have hL : LSeries d (2+(t:ℂ)*I) = -deriv dirichletBeta (2+(t:ℂ)*I+u)/dirichletBeta (2+(t:ℂ)*I+u) :=
    (tsum_congr (he _)).trans (beta_vonMangoldt_LSeries (hp t))
  rw [hL]
  simp only [shiftedKernelIntegrand,logDeriv,Pi.div_apply,neg_div,neg_mul]

end FujiiPaper
