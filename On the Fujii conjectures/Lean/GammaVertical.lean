import PrimeMellin
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open Set MeasureTheory
namespace FujiiPaper

theorem gamma_norm_le_real {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [id_eq]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < x from hx)]
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]; rfl

/-- Iteration of the Gamma recurrence trades imaginary height for arbitrary
inverse powers, without a complex Stirling expansion. -/
theorem gamma_height_power (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    |z.im|^n * ‖Complex.Gamma z‖ ≤ Real.Gamma (z.re+n) := by
  induction n generalizing z with
  | zero => simpa using gamma_norm_le_real hz
  | succ n ih =>
    have hz' : 0 < (z+1).re := by simp; linarith
    have h := ih hz'
    rw [Complex.Gamma_add_one _ (by intro he; simp [he] at hz),norm_mul] at h
    simp only [Complex.add_im,Complex.one_im,add_zero,Complex.add_re,Complex.one_re] at h
    calc
      _ = |z.im|^n * (|z.im| *‖Complex.Gamma z‖) := by rw [pow_succ]; ring
      _ ≤ |z.im|^n * (‖z‖*‖Complex.Gamma z‖) := by
        gcongr
        exact Complex.abs_im_le_norm z
      _ ≤ _ := by convert h using 1; push_cast; ring

theorem gamma_rapid_decay_strip (n : ℕ) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, l ≤ z.re → z.re ≤ u →
      |z.im|^n * ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℝ => Real.Gamma (x+n)) (Icc l u) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (g := Real.Gamma) (f := fun x : ℝ => x+n)
    · apply DifferentiableAt.continuousAt (𝕜 := ℝ)
      apply Real.differentiableAt_Gamma
      intro m he
      have hx' := hx.1
      linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
    · fun_prop
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hc
  refine ⟨Real.Gamma (v+n),Real.Gamma_pos_of_pos (by linarith [hv.1,Nat.cast_nonneg (α := ℝ) n]),?_⟩
  intro z hz hz'
  exact (gamma_height_power n (hl.trans_le hz)).trans (hm ⟨hz,hz'⟩)

/-- Scaling the Gamma argument and the prefactor preserves rapid decay
uniformly when the scale stays in a compact positive interval. -/
theorem scaled_gamma_strip (n : ℕ) {l u a₀ a₁ : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (a : ℝ), l ≤ z.re → z.re ≤ u →
      a₀ ≤ a → a ≤ a₁ → |z.im|^n * ‖Complex.Gamma (z/a)/a‖ ≤ C := by
  have ha := ha₀.trans_le ha₁
  obtain ⟨C,hC,h⟩ := gamma_rapid_decay_strip n (div_pos hl ha)
    (div_le_div₀ (hl.trans_le hlu).le hlu ha₀ ha₁)
  refine ⟨C*a₁^n/a₀,by positivity,fun z a hz hz' hlow hupp => ?_⟩
  have hpos := ha₀.trans_le hlow
  have hr : (z/(a:ℂ)).re = z.re/a := by simp [Complex.div_ofReal_re]
  have hi : (z/(a:ℂ)).im = z.im/a := by simp [Complex.div_ofReal_im]
  have hb := h (z/a) (hr ▸ div_le_div₀ (hl.trans_le hz).le hz hpos hupp)
    (hr ▸ div_le_div₀ (hl.trans_le hlu).le hz' ha₀ hlow)
  rw [hi,abs_div,abs_of_pos hpos,div_pow] at hb
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hpos.le]
  have hb' : |z.im|^n * ‖Complex.Gamma (z/a)‖ ≤ C*a^n := by
    apply (div_le_iff₀ (pow_pos hpos n)).mp
    convert hb using 1 <;> ring
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity) _ ha₀ hlow
  exact hb'.trans (by gcongr)

/-- Pointwise evaluation with any logarithm of the scaled Gamma value
has the same modulus for a real convolution order. -/
theorem mellin_lift_norm (r : ℝ) (w : ℂ) :
    ‖Complex.exp ((r:ℂ)*w)‖ = ‖Complex.exp w‖^r := by
  rw [Complex.norm_exp,Complex.norm_exp,← Real.exp_mul]
  congr 1
  simp [Complex.mul_re,mul_comm]

theorem mellin_rapid_decay_box (N : ℕ) {l u a₀ a₁ r₀ r₁ : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (ha : 0 < a₀) (ha' : a₀ ≤ a₁)
    (hr : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (a r : ℝ) (w : ℂ),
      l ≤ z.re → z.re ≤ u → a₀ ≤ a → a ≤ a₁ → r₀ ≤ r → r ≤ r₁ →
      1 ≤ |z.im| → Complex.exp w = Complex.Gamma (z/a)/a →
      |z.im|^N * ‖Complex.exp ((r:ℂ)*w)‖ ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((N:ℝ)/r₀)
  obtain ⟨C,hC,h⟩ := scaled_gamma_strip n hl hlu ha ha'
  refine ⟨(max C 1)^r₁,Real.rpow_pos_of_pos (lt_of_lt_of_le hC (le_max_left ..)) _,?_⟩
  intro z a r w hz hz' h₀ h₁ h₂ h₃ ht hw
  rw [mellin_lift_norm,hw]
  have hnr := (div_lt_iff₀ hr).mp hn
  have he : (N:ℝ) ≤ (n:ℝ)*r := hnr.le.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have hpow : |z.im|^N ≤ (|z.im|^n : ℝ)^r := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le ht he
  calc
    _ ≤ (|z.im|^n : ℝ)^r * ‖Complex.Gamma (z/a)/a‖^r :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (|z.im|^n * ‖Complex.Gamma (z/a)/a‖)^r :=
      (Real.mul_rpow (by positivity) (norm_nonneg _)).symm
    _ ≤ (max C 1)^r := Real.rpow_le_rpow (by positivity)
      ((h z a hz hz' h₀ h₁).trans (le_max_left ..)) (hr.trans_le h₂).le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_right ..) h₃

end FujiiPaper
