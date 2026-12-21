import GlobalThreshold

open Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- The substitution v=(zt)^(1/a) in the multiplicative convolution.
The prefactor is the Jacobian for dv/v. -/
private theorem exponential_dilation_integral (F : ℝ → ℝ) {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    (∫ v in Ioi (0:ℝ), Real.exp (-(v^a))*F (z^(-1/a)*v)/v) =
      ∫ t in Ioi (0:ℝ), Real.exp (-(z*t))*(a⁻¹*F (t^(1/a)))/t := by
  let f := fun v : ℝ => Real.exp (-(v^a))*F (z^(-1/a)*v)/v
  let g := fun u : ℝ => ((1/a)*u^(1/a-1))*f (u^(1/a))
  have he : (∫ v in Ioi (0:ℝ), f v) = ∫ u in Ioi (0:ℝ), g u :=
    (integral_comp_rpow_Ioi_of_pos (g := f) (one_div_pos.mpr ha)).symm
  have hd : (∫ t in Ioi (0:ℝ), z*g (z*t)) = ∫ u in Ioi (0:ℝ), g u := by
    rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hz]
    simp [smul_eq_mul,← mul_assoc,hz.ne']
  change (∫ v in Ioi (0:ℝ), f v) = _
  rw [he,← hd]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hzt := mul_pos hz ht'
  have hpow : ((z*t)^(1/a):ℝ)^a = z*t := by
    rw [← Real.rpow_mul hzt.le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have hcancel : z^(-1/a)*(z*t)^(1/a) = t^(1/a) := by
    rw [Real.mul_rpow hz.le ht'.le,← mul_assoc,← Real.rpow_add hz]
    ring_nf
    simp
  dsimp only [f,g]
  rw [hpow,hcancel,Real.rpow_sub hzt,Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hzt (1/a)).ne',hz.ne',ht'.ne',ha.ne']
  <;> ring

theorem race_laplace_density (kernel : MellinFamily) {a q z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    -race kernel a (q+1) (z^(-1/a)) =
      ∫ t in Ioi (0:ℝ), Real.exp (-(z*t))*(a⁻¹ * -race kernel a q (t^(1/a)))/t := by
  rw [race_fractional_convolution kernel ha hq zero_lt_one (Real.rpow_pos_of_pos hz _),← integral_neg]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
    (exponential_dilation_integral (fun t => -race kernel a q t) ha hz)
  intro v hv
  dsimp only
  rw [first_order_kernel_eq kernel ha hv]
  ring

/-- Absolute integrability is proved separately on the two residue classes
before taking the signed difference. -/
theorem race_laplace_density_integrable (kernel : MellinFamily) {a q z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-(z*t))*(a⁻¹ * -race kernel a q (t^(1/a)))/t) (Ioi 0) := by
  let X := z^(-1/a)
  have hX : 0 < X := Real.rpow_pos_of_pos hz _
  let S := fun (d : ℕ) (Y : ℝ) => ∑' p : {p : ℕ // p.Prime ∧ p % 4 = d}, kernel.K a q ((p.val:ℝ)/Y)
  have hclass (d : ℕ) (p₀ : {p : ℕ // p.Prime ∧ p % 4 = d}) :
      IntegrableOn (fun t : ℝ => Real.exp (-(z*t)) * (a⁻¹*S d (t^(1/a))) / t) (Ioi 0) := by
    let term := fun (p : {p : ℕ // p.Prime ∧ p % 4 = d}) (t : ℝ) =>
      Real.exp (-(z*t))*(a⁻¹*kernel.K a q ((p.val:ℝ)/t^(1/a)))/t
    have hp (p : {p : ℕ // p.Prime ∧ p % 4 = d}) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
    have he (p) : (∫ t in Ioi (0:ℝ), term p t) = kernel.K a (q+1) ((p.val:ℝ)/X) := by
      rw [kernel_fractional_convolution kernel ha hq zero_lt_one (div_pos (hp p) hX)]
      refine Eq.trans (exponential_dilation_integral (fun t => kernel.K a q ((p.val:ℝ)/t)) ha hz).symm
        (setIntegral_congr_fun measurableSet_Ioi ?_)
      intro v hv
      simp only [first_order_kernel_eq kernel ha hv,div_div,X]
    have hi (p) := Integrable.of_integral_ne_zero ((he p).trans_ne
      (kernel.positive _ _ _ ha (add_pos hq zero_lt_one) (div_pos (hp p) hX)).ne')
    have hn (p) : (∫ t in Ioi (0:ℝ), ‖term p t‖) = kernel.K a (q+1) ((p.val:ℝ)/X) := by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) (he p)
      intro t ht
      exact Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (inv_nonneg.mpr ha.le) (kernel.positive _ _ _ ha hq (div_pos (hp p) (Real.rpow_pos_of_pos ht _))).le)) ht.le)
    have hs := fractional_prime_class_summable kernel d ha (add_pos hq zero_lt_one) hX
    have ht := integral_tsum_of_summable_integral_norm hi (hs.congr fun p => (hn p).symm)
    apply Integrable.of_integral_ne_zero
    have hsum := ht.symm.trans (tsum_congr he)
    have H : (∫ t in Ioi (0:ℝ), Real.exp (-(z*t))*(a⁻¹*S d (t^(1/a)))/t) =
        ∑' p : {p : ℕ // p.Prime ∧ p % 4 = d}, kernel.K a (q+1) ((p.val:ℝ)/X) := by
      simpa only [term,S,div_eq_mul_inv,tsum_mul_left,tsum_mul_right] using hsum
    exact H.trans_ne (hs.tsum_pos (fun p => (kernel.positive _ _ _ ha (add_pos hq zero_lt_one)
      (div_pos (hp p) hX)).le) p₀ (kernel.positive _ _ _ ha (add_pos hq zero_lt_one) (div_pos (hp p₀) hX))).ne'
  have h := (hclass 3 ⟨3,by decide⟩).sub (hclass 1 ⟨5,by decide⟩)
  simpa only [race,S,neg_sub,mul_sub,sub_div] using h

theorem completelyMonotone_of_global_sign (kernel : MellinFamily) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (h : ∀ X > 0, race kernel a q X ≤ 0) :
    CompletelyMonotone (fun z => -race kernel a (q+1) (z^(-1/a))) := by
  let F := fun t : ℝ => a⁻¹ * -race kernel a q (t^(1/a))
  apply completelyMonotone_congr (g := fun x => laplaceStep F (1/x))
  · intro z hz
    simpa [laplaceStep,F,div_eq_mul_inv,mul_comm z] using race_laplace_density kernel ha hq hz
  · apply laplaceStep_completelyMonotone
    · intro t ht
      exact mul_nonneg (inv_nonneg.mpr ha.le) (neg_nonneg.mpr (h _ (Real.rpow_pos_of_pos ht _)))
    · intro X hX
      simpa [F,div_eq_mul_inv,mul_comm X⁻¹] using race_laplace_density_integrable kernel ha hq (inv_pos.mpr hX)

/-- The sufficient direction of the manuscript's complete-monotonicity
criterion, including the threshold whenever the global order is positive. -/
theorem completelyMonotone_above_globalOrder (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hg : 0 < globalOrder kernel a)
    (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0)
    (hr : 1 + globalOrder kernel a ≤ r) :
    CompletelyMonotone (fun z => -race kernel a r (z^(-1/a))) := by
  have hq : globalOrder kernel a ≤ r-1 := by linarith
  have h := completelyMonotone_of_global_sign kernel ha (hg.trans_le hq)
    ((all_scale_nonpositive_iff_globalOrder_le kernel ha hex (hg.trans_le hq)).mpr hq)
  simpa only [sub_add_cancel] using h

end
end FujiiPaper
