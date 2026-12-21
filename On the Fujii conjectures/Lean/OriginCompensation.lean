import HigherPowers
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

open Real
namespace FujiiPaper

private theorem reciprocal_square_tail :
    (∑' n : ℕ, 1/((n:ℝ)+3)^2) < 0.4 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 3
  rw [hasSum_zeta_two.tsum_eq] at h
  norm_num [Finset.sum_range_succ,Nat.cast_add] at h
  have hp' := sq_lt_sq' (by linarith [Real.pi_pos] : -(3.142:ℝ)<π)
    (by linarith [Real.pi_lt_d4] : π<3.142)
  simp only [one_div]
  linarith

theorem beta_origin_log_ratio_lt :
    log ((dirichletBeta 0).re/(dirichletBeta 2).re) < -1/2 := by
  have hb := dirichletBeta_two_lower
  have hp : 0 < (dirichletBeta 2).re := by linarith
  have h0 : (dirichletBeta 0).re = 1/2 := by rw [dirichletBeta_at_zero]; norm_num
  rw [h0]
  apply (log_lt_iff_lt_exp (by positivity)).mpr
  rw [show (-1/2:ℝ)=-(1/2) by ring,exp_neg,div_lt_iff₀ hp]
  have he : exp (1/2:ℝ)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
  have he' : exp (1/2:ℝ)<16/9 := by nlinarith [exp_one_lt_d9,sq_nonneg (exp (1/2:ℝ)-16/9)]
  rw [← div_eq_inv_mul,lt_div_iff₀ (exp_pos _)]
  linarith

/-- Integrating the real part of the actual residue at the origin. -/
theorem integrated_origin_residue :
    (∫ u : ℝ in (0:ℝ)..2, (-deriv dirichletBeta (u:ℂ)/dirichletBeta (u:ℂ)).re) =
      log ((dirichletBeta 0).re/(dirichletBeta 2).re) := by
  let B := fun u : ℝ => (dirichletBeta (u:ℂ)).re
  let D := fun u : ℝ => (deriv dirichletBeta (u:ℂ)).re
  have pos (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 2) : 0 < B u :=
    (dirichletBeta_nonnegative_axis (show 0 ≤ u from (Set.uIcc_of_le (by norm_num : (0:ℝ)≤2) ▸ hu).1)).1
  have hd (u : ℝ) : HasDerivAt B (D u) u :=
    (dirichletBeta_entire (u:ℂ)).differentiableAt.hasDerivAt.real_of_complex
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun u =>
    Complex.continuous_re.continuousAt.comp (((dirichletBeta_entire (u:ℂ)).deriv.continuousAt).comp
      Complex.continuous_ofReal.continuousAt)
  have hB : Continuous B := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
  have hint : IntervalIntegrable (fun u => -D u/B u) MeasureTheory.volume 0 2 := (hD.continuousOn.neg.div hB.continuousOn (fun u hu => (pos u hu).ne')).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => -log (B u)) (f' := fun u => -D u/B u)
    (fun u hu => by simpa only [neg_div] using ((hd u).log (pos u hu).ne').neg) hint
  calc
    _ = ∫ u : ℝ in (0:ℝ)..2, -D u/B u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hx : 0 ≤ u := (Set.uIcc_of_le (by norm_num : (0:ℝ)≤2) ▸ hu).1
      have hb : (B u:ℂ) = dirichletBeta (u:ℂ) := Complex.ext rfl
        (by simpa only [Complex.ofReal_im] using (dirichletBeta_nonnegative_axis hx).2.symm)
      dsimp only
      conv_lhs => rw [← hb]
      simp [D,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
    _ = _ := by
      rw [h,log_div (by have := (dirichletBeta_nonnegative_axis (x := 0) le_rfl).1; simpa using this.ne')
        (by have := (dirichletBeta_nonnegative_axis (x := 2) (by norm_num)).1; simpa using this.ne')]
      simp [B]; ring

private theorem prime_power_weight_norm_le_one (kernel : MellinFamily) {a : ℝ} (ha : 0<a)
    (y : ℝ) {n : ℕ} (hn : 2 ≤ n) : ‖weightedMangoldtTerm kernel a 1 y n‖ ≤ 1 := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hl := log_pos hp
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hc : ‖(ZMod.χ₄ (n : ZMod 4) : ℂ)‖ ≤ 1 := χ.norm_le_one _
  have hw : exp (-(((n:ℝ)*exp (-y))^a)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg (by positivity) _))
  rw [weightedMangoldtTerm, first_order_kernel_eq kernel ha
    (show 0 < (n:ℝ)*exp (-y) by positivity)]
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  calc
    _ ≤ (log n)⁻¹*((1*log n)*1) := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hl).le
      exact mul_le_mul (mul_le_mul hc ArithmeticFunction.vonMangoldt_le_log
        ArithmeticFunction.vonMangoldt_nonneg zero_le_one) hw (exp_pos _).le (by positivity)
    _ = 1 := by field_simp

private theorem shifted_reciprocal_square_summable :
    Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+3)^2) := by
  have hi : Function.Injective (fun n : ℕ => n+3) := by intro i j h; change i+3=j+3 at h; omega
  have hs := hasSum_zeta_two.summable.comp_injective hi
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using hs

/-- The residue constant absorbs the absolutely bounded part of the
prime-power sum left after integration up to the shift parameter two. -/
theorem origin_absorbs_shift_tail (kernel : MellinFamily) {a : ℝ} (ha : 0<a) (y : ℝ) :
    log ((dirichletBeta 0).re/(dirichletBeta 2).re) +
      ‖∑' n : ℕ, weightedMangoldtTerm kernel a 1 y (n+3) / (((n:ℂ)+3)^2)‖ < -0.1 := by
  let f := fun n : ℕ => weightedMangoldtTerm kernel a 1 y (n+3) / (((n:ℂ)+3)^2)
  have hs := shifted_reciprocal_square_summable
  have hb (n : ℕ) : ‖f n‖ ≤ 1/((n:ℝ)+3)^2 := by
    dsimp only [f]
    rw [norm_div,norm_pow,show (n:ℂ)+3 = ((↑n+3:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (prime_power_weight_norm_le_one kernel ha y (by omega)) (by positivity)
  have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hb hs
  have hh := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs)
  change _ + ‖∑' n, f n‖ < _
  linarith [reciprocal_square_tail,beta_origin_log_ratio_lt]

open MeasureTheory Set

private theorem shifted_log_mass {p : ℝ} (hp : 1 < p) :
    (∫ u : ℝ in Ioi 2, log p * p^(-u)) = 1/p^2 := by
  have hl := log_pos hp
  simp_rw [rpow_def_of_pos (zero_lt_one.trans hp), show ∀ u : ℝ, log p * -u = (-log p)*u by intro u; ring]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hl)]
  rw [show -log p*2 = -(log p+log p) by ring,exp_neg,exp_add,exp_log (zero_lt_one.trans hp)]
  field_simp <;> ring

theorem shift_tail_eq_damped_sum (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ u : ℝ in Ioi 2, ∑' n : ℕ, (log ((n:ℝ)+3)*((n:ℝ)+3)^(-u)) •
      weightedMangoldtTerm kernel a 1 y (n+3)) =
        ∑' n : ℕ, weightedMangoldtTerm kernel a 1 y (n+3) / (((n:ℂ)+3)^2) := by
  let f := fun n : ℕ => weightedMangoldtTerm kernel a 1 y (n+3)
  let w := fun (n : ℕ) (u : ℝ) => log ((n:ℝ)+3)*((n:ℝ)+3)^(-u)
  have hp (n : ℕ) : 1 < (n:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi (n : ℕ) : IntegrableOn (w n) (Ioi 2) := by
    apply Integrable.of_integral_ne_zero
    exact (shifted_log_mass (hp n)).trans_ne (by positivity)
  have hn (n : ℕ) (u : ℝ) : 0 ≤ w n u := mul_nonneg (log_pos (hp n)).le (by positivity)
  have hbound (n : ℕ) : ‖f n‖ ≤ 1 := prime_power_weight_norm_le_one kernel ha y (by omega)
  have hswap := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (2:ℝ)))
    (F := fun (n : ℕ) (u : ℝ) => w n u • f n) (fun n => (hi n).smul_const _)
    (by
      simp only [norm_smul,Real.norm_of_nonneg (hn _ _),integral_mul_const]
      apply Summable.of_nonneg_of_le _ _ shifted_reciprocal_square_summable
      · intro n; change 0 ≤ (∫ u in Ioi 2, w n u)*‖f n‖
        rw [show (∫ u in Ioi 2, w n u) = _ from shifted_log_mass (hp n)]; positivity
      · intro n; change (∫ u in Ioi 2, w n u)*‖f n‖ ≤ _
        rw [show (∫ u in Ioi 2, w n u) = _ from shifted_log_mass (hp n)]
        exact mul_le_of_le_one_right (by positivity) (hbound n))
  change (∫ u in Ioi 2, ∑' n, w n u • f n) = _
  apply hswap.symm.trans
  apply tsum_congr
  intro n
  rw [integral_smul_const,show (∫ u in Ioi 2, w n u) = _ from shifted_log_mass (hp n),Complex.real_smul]
  push_cast; dsimp [f]; ring

theorem origin_and_integrated_tail_negative (kernel : MellinFamily) {a : ℝ} (ha : 0<a) (y : ℝ) :
    (∫ u : ℝ in (0:ℝ)..2, (-deriv dirichletBeta (u:ℂ)/dirichletBeta (u:ℂ)).re) +
      ‖∫ u : ℝ in Ioi 2, ∑' n : ℕ, (log ((n:ℝ)+3)*((n:ℝ)+3)^(-u)) •
        weightedMangoldtTerm kernel a 1 y (n+3)‖ < -0.1 := by
  rw [integrated_origin_residue,shift_tail_eq_damped_sum kernel ha y]
  exact origin_absorbs_shift_tail kernel ha y

end FujiiPaper
