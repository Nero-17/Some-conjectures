import ArithmeticThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- Every fixed Mellin mode approaches unit amplitude and zero phase as the
positive order decreases to zero. -/
theorem kernel_mellin_small_order_limit (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun r : ℝ => mellin (fun t => (kernel.K a r t : ℂ)) z) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨w,_,hw⟩ := kernel_branch_at kernel ha hz
  have hc : Continuous (fun r : ℝ => Complex.exp ((r:ℂ)*w)) := by fun_prop
  have h := hc.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
  apply Tendsto.congr' _ (show Tendsto (fun r : ℝ => Complex.exp ((r:ℂ)*w))
      (𝓝[>] 0) (𝓝 1) by simpa using h.tendsto)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hw r hr).symm

/-- For a conjugate pair of critical zeros the combined real coefficients
exceed twice the square bias at every sufficiently small positive order. -/
theorem small_order_two_coefficients_exceed_bias (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    (ρ σ : CriticalBetaZero) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (mellin (fun t => (kernel.K a r t:ℂ)) (1/2)).re <
        ((betaMultiplicity ρ.val : ℝ) * (mellin (fun t => (kernel.K a r t:ℂ)) ρ.val).re +
         (betaMultiplicity σ.val : ℝ) * (mellin (fun t => (kernel.K a r t:ℂ)) σ.val).re) := by
  have lim (z : ℂ) (hz : 0 < z.re) := Complex.continuous_re.continuousAt.tendsto.comp
    (kernel_mellin_small_order_limit kernel ha hz)
  have left := lim (1/2) (by norm_num)
  have right := ((lim ρ.val (by rw [ρ.property.1]; norm_num)).const_mul (betaMultiplicity ρ.val:ℝ)).add
    ((lim σ.val (by rw [σ.property.1]; norm_num)).const_mul (betaMultiplicity σ.val:ℝ))
  have hm (w : CriticalBetaZero) : 1 ≤ (betaMultiplicity w.val:ℝ) := by
    exact_mod_cast (betaMultiplicity_pos_iff w.val).mpr w.property.2
  apply left.eventually_lt right
  simp only [Complex.one_re,mul_one]
  linarith [hm ρ,hm σ]

/-- The Abel mean of one Fourier mode, with exponential density on the
positive half-line. -/
theorem abel_phase_integral {b : ℝ} (hb : 0 < b) (v : ℝ) :
    (∫ y in Ioi (0:ℝ), (b:ℂ)*Complex.exp (((-(b:ℂ)) + (v:ℂ)*I)*y)) =
      -(b:ℂ) / (-(b:ℂ) + (v:ℂ)*I) := by
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (by simp [Complex.mul_re]; exact hb) 0]
  simp
  ring

/-- Abel damping retains exactly the modes at the specified frequency in an
absolutely convergent phase series. Repeated frequencies retain their sum. -/
theorem abel_select_frequency {ι : Type*} (v : ι → ℝ) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (u : ℝ) :
    Tendsto (fun b : ℝ => ∑' i, c i * ((b:ℂ) / ((b:ℂ) - ((v i-u:ℝ):ℂ)*I)))
      (𝓝[>] 0) (𝓝 (∑' i, if v i = u then c i else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hc
  · intro i
    by_cases he : v i = u
    · simp only [if_pos he,he,sub_self,Complex.ofReal_zero,zero_mul,sub_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp [Complex.ofReal_ne_zero.mpr (show 0 < b from hb).ne']
    · simp only [if_neg he]
      have hden : (0:ℂ) - ((v i-u:ℝ):ℂ)*I ≠ 0 := by
        simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he)) Complex.I_ne_zero
      have h0 : Tendsto (fun b : ℝ => (b:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
        Complex.continuous_ofReal.continuousAt.continuousWithinAt
      simpa using (h0.div (h0.sub_const _) hden).const_mul (c i)
  · filter_upwards [self_mem_nhdsWithin] with b hb i
    have hb' : 0 < b := hb
    have hden : b ≤ ‖(b:ℂ) - ((v i-u:ℝ):ℂ)*I‖ := by
      simpa [Complex.sub_re,Complex.mul_re,abs_of_pos hb'] using
        Complex.abs_re_le_norm ((b:ℂ) - ((v i-u:ℝ):ℂ)*I)
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hb'.le]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hb'.trans_le hden)).mpr hden)

theorem abel_mean_phase_series {ι : Type*} [Countable ι] (v : ι → ℝ) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ y in Ioi (0:ℝ), ((b:ℂ)*Complex.exp ((-(b:ℂ) - (u:ℂ)*I)*y)) *
        ∑' i, c i * Complex.exp (I*(v i*y:ℝ))) =
      ∑' i, c i * ((b:ℂ) / ((b:ℂ) - ((v i-u:ℝ):ℂ)*I)) := by
  let f := fun i (y : ℝ) => c i * ((b:ℂ)*Complex.exp ((-(b:ℂ) + ((v i-u:ℝ):ℂ)*I)*y))
  have hn (i : ι) (y : ℝ) : ‖f i y‖ = ‖c i‖ * (b*Real.exp (-b*y)) := by
    simp [f,norm_mul,Complex.norm_exp,Complex.mul_re,abs_of_pos hb]
  have hw : IntegrableOn (fun y : ℝ => b*Real.exp (-b*y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) := by
    apply (hw.const_mul ‖c i‖).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [f]
      fun_prop
    · exact Eventually.of_forall fun y => (hn i y).le
  have hs : Summable (fun i => ∫ y in Ioi (0:ℝ), ‖f i y‖) := by
    simp only [hn,integral_const_mul]
    exact hc.mul_right _
  have hpt (y : ℝ) : ((b:ℂ)*Complex.exp ((-(b:ℂ) - (u:ℂ)*I)*y)) *
        (∑' i, c i * Complex.exp (I*(v i*y:ℝ))) = ∑' i, f i y := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [f]
    push_cast
    rw [show ((-(b:ℂ) + ((v i:ℂ)-u)*I)*y) =
      ((-(b:ℂ) - (u:ℂ)*I)*y) + I*((v i:ℂ)*y) by ring,Complex.exp_add]
    ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro i
  dsimp only [f]
  rw [integral_const_mul,abel_phase_integral hb]
  congr 1
  rw [show -(b:ℂ) + ((v i-u:ℝ):ℂ)*I = -((b:ℂ)-((v i-u:ℝ):ℂ)*I) by ring,neg_div_neg_eq]

theorem phase_series_abel_coefficient {ι : Type*} [Countable ι] (v : ι → ℝ)
    (hv : Function.Injective v) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖)) (j : ι) :
    Tendsto (fun b : ℝ => ∫ y in Ioi (0:ℝ),
      ((b:ℂ)*Complex.exp ((-(b:ℂ) - (v j:ℂ)*I)*y)) *
        ∑' i, c i * Complex.exp (I*(v i*y:ℝ))) (𝓝[>] 0) (𝓝 (c j)) := by
  classical
  have he : (∑' i, if v i = v j then c i else 0) = c j := by
    rw [tsum_eq_single j (fun i hij => if_neg (fun h => hij (hv h)))]
    simp
  have h := abel_select_frequency v c hc (v j)
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (abel_mean_phase_series v c hc (v j) hb).symm

theorem criticalOrder_pos_iff_positive_profile (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a : ℝ} (ha : 0 < a) :
    0 < criticalOrder kernel a ↔ ∃ r y : ℝ, 0 < r ∧ 0 < betaRaceProfile kernel a r y := by
  constructor
  · intro hp
    obtain ⟨r,hr,hrc⟩ := exists_between hp
    have hm := ((race_on_open_sides_of_criticalOrder kernel hRH ha hr).1 hrc).1
    by_contra! hn
    exact hm.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨y,rfl⟩; exact hn r y hr))
  · rintro ⟨r,y,hr,hy⟩
    obtain ⟨q,hrq,hq⟩ := exists_contact_order_of_positive_profile kernel ha hr hy
    rw [criticalOrder_eq_of_spectral_zero kernel hRH ha (hr.trans hrq) hq]
    exact hr.trans hrq

end
end FujiiPaper
