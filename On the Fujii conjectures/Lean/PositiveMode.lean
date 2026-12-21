import SmallOrder

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

private def abelMode (b u y : ℝ) : ℂ := (b:ℂ)*Complex.exp ((-(b:ℂ) - (u:ℂ)*I)*y)

private theorem abelMode_norm {b : ℝ} (hb : 0 < b) (u y : ℝ) :
    ‖abelMode b u y‖ = b*Real.exp (-b*y) := by
  simp [abelMode,Complex.norm_exp,Complex.mul_re,abs_of_pos hb]

private theorem abelMode_pair (b u y : ℝ) :
    abelMode b 0 y - (abelMode b u y + abelMode b (-u) y)/2 =
      (b*Real.exp (-b*y)*(1-Real.cos (u*y)) : ℝ) := by
  have h (t : ℝ) : abelMode b t y =
      ((b*Real.exp (-b*y):ℝ):ℂ) * Complex.exp (-((t*y:ℝ):ℂ)*I) := by
    dsimp [abelMode]
    push_cast
    rw [show (-(b:ℂ)-(t:ℂ)*I)*(y:ℂ) = -(b:ℂ)*y + -((t:ℂ)*y)*I by ring,Complex.exp_add]
    ring
  simp only [h,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,mul_one,neg_mul,
    Complex.ofReal_neg,neg_neg,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cos,Complex.cos]
  ring

/-- Positivity of the real profile bounds a pair of opposite Fourier
coefficients by its constant coefficient. -/
theorem opposite_coefficients_le_of_nonnegative {ι : Type*} [Countable ι]
    (v : ι → ℝ) (hv : Function.Injective v) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (k j l : ι) (hk : v k = 0) (hl : v l = -v j)
    (hpos : ∀ y : ℝ, 0 ≤ (∑' i, c i * Complex.exp (I*(v i*y:ℝ))).re) :
    (c j).re + (c l).re ≤ 2*(c k).re := by
  let S := fun y : ℝ => ∑' i, c i * Complex.exp (I*(v i*y:ℝ))
  have hnorm (i : ι) (y : ℝ) : ‖c i * Complex.exp (I*(v i*y:ℝ))‖ = ‖c i‖ := by
    simp [Complex.norm_exp,Complex.mul_re]
  have hS : Continuous S := continuous_tsum (fun i => by fun_prop) hc (fun i y => (hnorm i y).le)
  let A := fun (b u : ℝ) => ∫ y in Ioi (0:ℝ), abelMode b u y * S y
  have hlim (i : ι) : Tendsto (fun b => A b (v i)) (𝓝[>] 0) (𝓝 (c i)) :=
    phase_series_abel_coefficient v hv c hc i
  have hp {b : ℝ} (hb : 0 < b) : 0 ≤ (A b 0 - (A b (v j)+A b (-v j))/2).re := by
    have hi (u : ℝ) : IntegrableOn (fun y => abelMode b u y * S y) (Ioi 0) := by
      apply (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b).mul_const (∑' i, ‖c i‖)).mono'
      · apply Continuous.aestronglyMeasurable
        exact (show Continuous (abelMode b u) by unfold abelMode; fun_prop).mul hS
      · apply Eventually.of_forall
        intro y
        rw [norm_mul,abelMode_norm hb]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.le (Real.exp_pos _).le)
        apply (norm_tsum_le_tsum_norm (by simpa only [hnorm] using hc)).trans_eq
        simp only [hnorm]
    let F := fun y => abelMode b 0 y*S y - (abelMode b (v j) y*S y+abelMode b (-v j) y*S y)/2
    have hF : IntegrableOn F (Ioi 0) := (hi 0).sub (((hi _).add (hi _)).div_const 2)
    have he : A b 0 - (A b (v j)+A b (-v j))/2 = ∫ y in Ioi (0:ℝ), F y := by
      dsimp only [A,F]
      refine Eq.trans ?_ (integral_sub (hi 0) (((hi (v j)).add (hi (-v j))).div_const 2)).symm
      simp only [Pi.add_apply]
      rw [integral_div,
        integral_add (hi _) (hi _)]
    rw [he]
    change 0 ≤ @RCLike.re ℂ _ (∫ y in Ioi (0:ℝ), F y)
    rw [← integral_re hF]
    apply integral_nonneg
    intro y
    change 0 ≤ (F y).re
    have hf : F y = (abelMode b 0 y-(abelMode b (v j) y+abelMode b (-v j) y)/2)*S y := by
      dsimp [F]; ring
    rw [hf,abelMode_pair]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le)
      (sub_nonneg.mpr (Real.cos_le_one _))) (hpos y)
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((hlim k).sub (((hlim j).add (hlim l)).div_const 2))
  have he : 0 ≤ (c k - (c j+c l)/2).re := ge_of_tendsto h (by
    filter_upwards [self_mem_nhdsWithin] with b hb
    simpa [hk,hl] using hp (b := b) hb)
  simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re] at he
  linarith

/-- One critical beta zero suffices to produce positive profile values at
every sufficiently small positive order. -/
theorem small_order_positive_profile_of_zero (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (ρ : CriticalBetaZero) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y : ℝ, 0 < betaRaceProfile kernel a r y := by
  classical
  let σ : CriticalBetaZero := ⟨star ρ.val,ρ.property.1,dirichletBeta_conjugate_zero
    (by rw [ρ.property.1]; norm_num) ρ.property.2⟩
  have hn (w : CriticalBetaZero) : w.val.im ≠ 0 :=
    dirichletBeta_zero_im_ne_zero w.property.2 (by rw [w.property.1]; norm_num)
  let v : Unit ⊕ CriticalBetaZero → ℝ := Sum.elim (fun _ => 0) (fun w => w.val.im)
  have hv : Function.Injective v := by
    rintro (k|k) (l|l) he
    · rfl
    · exact False.elim (hn l he.symm)
    · exact False.elim (hn k he)
    · exact congrArg Sum.inr (Subtype.ext (Complex.ext (k.property.1.trans l.property.1.symm) he))
  haveI : Countable CriticalBetaZero := by
    have h := beta_zero_height_summable.countable_support
    have hp (w : CriticalBetaZero) : 0 < (betaMultiplicity w.val : ℝ)/(2+|w.val.im|)^3 := by
      have hn' := (betaMultiplicity_pos_iff w.val).mpr w.property.2
      positivity
    have hu : Function.support (fun w : CriticalBetaZero => (betaMultiplicity w.val : ℝ)/(2+|w.val.im|)^3) = univ :=
      eq_univ_of_forall (fun w => (hp w).ne')
    rw [hu] at h
    exact countable_univ_iff.mp h
  filter_upwards [self_mem_nhdsWithin,small_order_two_coefficients_exceed_bias kernel ha ρ σ] with r hr hs
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  let c : Unit ⊕ CriticalBetaZero → ℂ := Sum.elim (fun _ => M (1/2)/2)
    (fun w => (betaMultiplicity w.val:ℂ)*M w.val)
  have hc : Summable (fun i => ‖c i‖) :=
    (HasSum.sum (f := fun i => ‖c i‖) (summable_of_finite_support (Set.toFinite _)).hasSum
      (beta_profile_coefficients_summable kernel ha hr).hasSum).summable
  by_contra! h
  have hpos (y : ℝ) : 0 ≤ (∑' i, c i * Complex.exp (I*(v i*y:ℝ))).re := by
    let f := fun i => c i * Complex.exp (I*(v i*y:ℝ))
    have hf : Summable f := hc.of_norm_bounded fun i => by simp [f,Complex.norm_exp,Complex.mul_re]
    rw [show (∑' i, c i * Complex.exp (I*(v i*y:ℝ))) = ∑' i, f i from rfl,
      Summable.tsum_sum (f := f) (summable_of_finite_support (Set.toFinite _)) (hf.comp_injective Sum.inr_injective)]
    have hy := h y
    change -(M (1/2)/2 + ∑' w : CriticalBetaZero, (betaMultiplicity w.val:ℂ)*M w.val*Complex.exp (I*(w.val.im*y:ℝ))).re ≤ 0 at hy
    simpa [f,c,v] using neg_nonpos.mp hy
  have hh := opposite_coefficients_le_of_nonnegative v hv c hc (.inl ()) (.inr ρ) (.inr σ)
    rfl rfl hpos
  simp [c,Complex.mul_re] at hh
  change (M (1/2)).re < _ at hs
  simp only [M] at hs hh
  linarith

theorem criticalOrder_pos_of_zero (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a : ℝ} (ha : 0 < a) (ρ : CriticalBetaZero) : 0 < criticalOrder kernel a := by
  apply (criticalOrder_pos_iff_positive_profile kernel hRH ha).mpr
  obtain ⟨r,hr,y,hy⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (small_order_positive_profile_of_zero kernel ha ρ)).exists
  exact ⟨r,y,hr,hy⟩

end
end FujiiPaper
