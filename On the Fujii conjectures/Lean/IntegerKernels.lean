import PrimeConvolution
import Mathlib.Analysis.PSeries

open Filter Set MeasureTheory
namespace FujiiPaper
noncomputable section

/-- Mellin moment of a positive dilation, including its Jacobian. This
identity uses only the defining moments, before invoking any recursion. -/
theorem scaled_kernel_mellin (kernel : MellinFamily) {a r s v : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hv : 0 < v) :
    (∫ t in Ioi (0:ℝ), kernel.K a r (t/v) * t^(s-1) / v) =
      v^(s-1) * (Real.Gamma (s/a)/a)^r := by
  let f (t : ℝ) := kernel.K a r (t/v) * t^(s-1) / v
  have hchange : (∫ t in Ioi (0:ℝ), v * f (v*t)) = ∫ t in Ioi (0:ℝ), f t := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hv]
    simp [smul_eq_mul, ← mul_assoc, hv.ne']
  change (∫ t in Ioi (0:ℝ), f t) = _
  rw [← hchange, ← (kernel.moments a r s ha hr hs).2, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp [f]
  rw [mul_div_cancel_left₀ _ hv.ne', Real.mul_rpow hv.le (show 0 ≤ t from le_of_lt ht)]
  field_simp
  <;> ring

/-- After exchanging the two positive integrations in the recursive kernel,
the additional exponential factor contributes precisely one Gamma factor. -/
theorem iterated_kernel_mellin (kernel : MellinFamily) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∫ v in Ioi (0:ℝ), Real.exp (-v) *
      (∫ t in Ioi (0:ℝ), kernel.K 1 r (t/v) * t^(s-1) / v)) =
      Real.Gamma s ^ (r+1) := by
  calc
    _ = ∫ v in Ioi (0:ℝ), (Real.Gamma s)^r * (Real.exp (-v) * v^(s-1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only
      rw [scaled_kernel_mellin kernel zero_lt_one hr hs hv]
      simp only [div_one]
      ring
    _ = _ := by
      rw [integral_const_mul, ← Real.Gamma_eq_integral hs,
        Real.rpow_add (Real.Gamma_pos_of_pos hs), Real.rpow_one]

/-- Absolute integrability for exchanging the two positive variables in
the Mellin transform of the exponential convolution. -/
theorem kernel_mellin_prod_integrable (kernel : MellinFamily) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-p.1) * (kernel.K 1 r (p.2/p.1) * p.2^(s-1) / p.1))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let m : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      Real.exp (-p.1) * (kernel.K 1 r (p.2/p.1) * p.2^(s-1) / p.1)) (m.prod m) := by
    dsimp [m]
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.div _ continuous_fst.continuousOn (fun p hp => hp.1.ne')
    apply ContinuousOn.mul
    · exact (kernel.continuousOn _ _ zero_lt_one hr).comp
        (continuous_snd.continuousOn.div continuous_fst.continuousOn (fun p hp => hp.1.ne'))
        (fun p hp => show 0 < p.2 / p.1 from div_pos hp.2 hp.1)
    · exact continuous_snd.continuousOn.rpow_const (fun p hp => Or.inl hp.2.ne')
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [scaled_kernel_mellin kernel zero_lt_one hr hs hv]
    have hg := Real.Gamma_pos_of_pos hs
    simp only [div_one]
    exact (mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hg _)).ne'
  · apply ((Real.GammaIntegral_convergent hs).mul_const ((Real.Gamma s)^r)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have he : (∫ t in Ioi (0:ℝ), ‖Real.exp (-v) * (kernel.K 1 r (t/v) * t^(s-1) / v)‖) =
        ∫ t in Ioi (0:ℝ), Real.exp (-v) * (kernel.K 1 r (t/v) * t^(s-1) / v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      apply Real.norm_of_nonneg
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg
        (kernel.positive _ _ _ zero_lt_one hr (div_pos ht hv)).le (Real.rpow_pos_of_pos ht _).le) hv.le)
    change _ = ∫ t in Ioi (0:ℝ), ‖Real.exp (-v) * (kernel.K 1 r (t/v) * t^(s-1) / v)‖
    rw [he, integral_const_mul, scaled_kernel_mellin kernel zero_lt_one hr hs hv]
    simp [mul_assoc]

/-- Mellin transform of the pointwise convolution from Fujii's recursion. -/
theorem convolution_kernel_mellin (kernel : MellinFamily) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ),
      (∫ v in Ioi (0:ℝ), Real.exp (-v) * kernel.K 1 r (t/v) / v) * t^(s-1)) =
      Real.Gamma s ^ (r+1) := by
  let f := fun v t : ℝ => Real.exp (-v) * (kernel.K 1 r (t/v) * t^(s-1) / v)
  calc
    _ = ∫ t in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), f v t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp [f]; ring
    _ = ∫ v in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), f v t :=
      (integral_integral_swap (f := f) (kernel_mellin_prod_integrable kernel hr hs)).symm
    _ = _ := by
      simp only [f, integral_const_mul]
      exact iterated_kernel_mellin kernel hr hs

/-- Fujii's defining recursion, stated pointwise on the positive half-line. -/
def IntegerKernelRecursion (kernel : MellinFamily) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ z : ℝ, 0 < z →
    kernel.K 1 (k+1 : ℕ) z =
      ∫ v in Ioi (0:ℝ), Real.exp (-v) * kernel.K 1 k (z/v) / v

theorem scaled_kernel_recursion {kernel : MellinFamily} (h : IntegerKernelRecursion kernel)
    {k : ℕ} (hk : 1 ≤ k) {p X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    kernel.K 1 (k+1 : ℕ) (p/X) =
      ∫ t in Ioi (0:ℝ), Real.exp (-(t/X)) * kernel.K 1 k (p/t) / t := by
  rw [h k hk _ (div_pos hp hX)]
  let f (t : ℝ) := Real.exp (-(t/X)) * kernel.K 1 k (p/t) / t
  have eq : (∫ v in Ioi (0:ℝ), X * f (X*v)) = ∫ t in Ioi (0:ℝ), f t := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hX]
    simp [smul_eq_mul, ← mul_assoc, hX.ne']
  rw [← eq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : v ≠ 0 := (show 0 < v from hv).ne'
  simp only [f, mul_div_cancel_left₀ _ hX.ne', div_div]
  field_simp <;> ring

/-- One more exponential convolution is decreasing, even if the kernel at
the preceding order is only known to be positive. -/
theorem iterated_antitone {kernel : MellinFamily} (h : IntegerKernelRecursion kernel)
    {k : ℕ} (hk : 1 ≤ k) : AntitoneOn (kernel.K 1 (k+1 : ℕ)) (Ioi 0) := by
  have repr (z : ℝ) (hz : 0 < z) : kernel.K 1 (k+1 : ℕ) z =
      ∫ t in Ioi (0:ℝ), Real.exp (-(t*z)) * kernel.K 1 k (1/t) / t := by
    simpa using scaled_kernel_recursion h hk (p := 1) zero_lt_one (X := 1/z) (one_div_pos.mpr hz)
  have hi (z : ℝ) (hz : 0 < z) :
      IntegrableOn (fun t => Real.exp (-(t*z)) * kernel.K 1 k (1/t) / t) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [← repr z hz]
    exact (kernel.positive _ _ _ zero_lt_one (by positivity) hz).ne'
  intro u hu v hv huv
  rw [repr u hu, repr v hv]
  apply setIntegral_mono_on (hi v hv) (hi u hu) measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hp := kernel.positive 1 (k : ℝ) (1/t) zero_lt_one
    (by exact_mod_cast (by omega : 0 < k)) (one_div_pos.mpr ht')
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left huv ht'.le))) hp.le) ht'.le

/-- A decreasing positive kernel with unit second Mellin moment satisfies
K(u) ≤ 4/u². This suffices for absolute convergence of every prime class. -/
theorem kernel_quadratic_bound (kernel : MellinFamily) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hm : AntitoneOn (kernel.K 1 r) (Ioi 0)) : kernel.K 1 r u ≤ 4 / u^2 := by
  have moment := kernel.moments 1 r 2 zero_lt_one hr (by norm_num)
  have hM : IntegrableOn (fun t => kernel.K 1 r t * t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), kernel.K 1 r t * t) = 1 := by norm_num [Real.Gamma_two] at moment ⊢; exact moment
  have hsub : Ioc (u/2) u ⊆ Ioi (0:ℝ) := fun t ht => lt_trans (by positivity) ht.1
  have hbound : (∫ _ in Ioc (u/2) u, kernel.K 1 r u * (u/2)) ≤ 1 := calc
    _ ≤ ∫ t in Ioc (u/2) u, kernel.K 1 r t * t := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hM.1.mono_set hsub) measurableSet_Ioc
      intro t ht
      exact mul_le_mul (hm (hsub ht) hu ht.2) ht.1.le (by positivity)
        (kernel.positive _ _ _ zero_lt_one hr (hsub ht)).le
    _ ≤ ∫ t in Ioi (0:ℝ), kernel.K 1 r t * t := by
      apply setIntegral_mono_set hM.1 _ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (kernel.positive _ _ _ zero_lt_one hr ht).le ht.le
    _ = _ := hM.2
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
  nlinarith

/-- A common integrable majorant when the scale stays above half its fixed value. -/
theorem convolution_local_majorant (kernel : MellinFamily) {r x z v : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hz : x/2 < z) (hv : 0 < v)
    (hm : AntitoneOn (kernel.K 1 r) (Ioi 0)) :
    ‖Real.exp (-v) * kernel.K 1 r (z/v) / v‖ ≤
      (16 / x^2) * (Real.exp (-v) * v) := by
  have hz' : 0 < z := by linarith
  have h := kernel_quadratic_bound kernel hr (div_pos hz' hv) hm
  have hsq : x^2 ≤ 4*z^2 := by
    nlinarith [mul_self_le_mul_self hx.le (show x ≤ 2*z by linarith)]
  have hcomparison : 4 / (z/v)^2 ≤ 16*v^2 / x^2 := by
    rw [div_pow, div_div_eq_mul_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hz') (sq_pos_of_pos hx)).2
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg v)]
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
    (kernel.positive _ _ _ zero_lt_one hr (div_pos hz' hv)).le) hv.le)]
  calc
    _ ≤ Real.exp (-v) * (16*v^2 / x^2) / v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.trans hcomparison)
        (Real.exp_pos _).le) hv.le
    _ = _ := by field_simp <;> ring

theorem continuousOn_exponential_convolution (kernel : MellinFamily) {r : ℝ}
    (hr : 0 < r) (hm : AntitoneOn (kernel.K 1 r) (Ioi 0)) :
    ContinuousOn (fun z : ℝ =>
      ∫ v in Ioi (0:ℝ), Real.exp (-v) * kernel.K 1 r (z/v) / v) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hnear := lt_mem_nhds (show x/2 < x by change 0 < x at hx; linarith)
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun v : ℝ => (16/x^2) * (Real.exp (-v) * v))
  · filter_upwards [hnear] with z hz
    have hz' : 0 < z := lt_trans (half_pos hx) hz
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div _ continuous_id.continuousOn (fun v hv => hv.ne')
    apply ContinuousOn.mul (by fun_prop)
    exact (kernel.continuousOn _ _ zero_lt_one hr).comp
      (continuousOn_const.div continuous_id.continuousOn (fun v hv => hv.ne'))
      (fun v hv => div_pos hz' hv)
  · filter_upwards [hnear] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact convolution_local_majorant kernel hr hx hz hv hm
  · have h := (Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num)).const_mul (16/x^2)
    norm_num at h
    exact h
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hc := (kernel.continuousOn _ _ zero_lt_one hr).continuousAt
      (isOpen_Ioi.mem_nhds (show x/v ∈ Ioi (0:ℝ) from div_pos (show 0 < x from hx) (show 0 < v from hv)))
    have hscale : ContinuousAt (fun z : ℝ => z/v) x := continuousAt_id.div_const v
    have hk : ContinuousAt (fun z : ℝ => kernel.K 1 r (z/v)) x :=
      ContinuousAt.comp (f := fun z : ℝ => z/v) hc hscale
    have hf : ContinuousAt (fun z : ℝ => Real.exp (-v) * kernel.K 1 r (z/v) / v) x :=
      (continuousAt_const.mul hk).div_const v
    exact hf.tendsto

theorem integer_race_convolution (kernel : MellinFamily) (hrec : IntegerKernelRecursion kernel) :
    (∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * (-race kernel 1 k t) / t) (Ioi 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      -race kernel 1 (k+1 : ℕ) X = laplaceStep (fun t => -race kernel 1 k t) X) := by
  apply race_convolution kernel
  · intro k hk X hX r
    have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4 * X^2)).subtype
      {p : ℕ | p.Prime ∧ p % 4 = r}
    apply hs.of_norm_bounded
    intro p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.1.pos
    have hz := div_pos hp hX
    rw [Real.norm_of_nonneg (kernel.positive _ _ _ zero_lt_one (by positivity) hz).le]
    apply (kernel_quadratic_bound kernel (by positivity) hz (iterated_antitone hrec hk)).trans_eq
    dsimp
    field_simp
  · intro k hk X hX p hp
    exact scaled_kernel_recursion hrec hk (by exact_mod_cast hp.pos) hX

/-- Full integer-order theorem from the first-order sign theorem and the
identifications of the Mellin family with Fujii's defining integer kernels. -/
theorem integerSlice_of_first_order (kernel : MellinFamily)
    (hexp : ∀ t > 0, kernel.K 1 1 t = Real.exp (-t))
    (hrec : IntegerKernelRecursion kernel)
    (hbase : (∀ X, 0 < X → race kernel 1 1 X < 0) ∧ Tendsto (race kernel 1 1) atTop atBot) :
    IntegerSlice kernel :=
  integerSlice_of_convolution kernel hexp hbase (integer_race_convolution kernel hrec).1
    (integer_race_convolution kernel hrec).2

/-- The original conjecture (ii) needs only divergence at order one,
allowing arbitrary signs on the bounded scales. -/
theorem fujiiII_iff_first (kernel : MellinFamily) (hrec : IntegerKernelRecursion kernel) :
    (∀ k : ℕ, 1 ≤ k → Tendsto (race kernel 1 k) atTop atBot) ↔
      Tendsto (race kernel 1 1) atTop atBot := by
  constructor
  · intro h
    simpa using h 1 le_rfl
  · intro h k hk
    obtain ⟨hi, hstep⟩ := integer_race_convolution kernel hrec
    induction k, hk using Nat.le_induction with
    | base => simpa using h
    | succ k hk ih =>
      apply tendsto_neg_atTop_iff.mp
      apply (laplaceStep_diverges_of_diverges (tendsto_neg_atTop_iff.mpr ih) (hi k hk)).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX using (hstep k hk X hX).symm

theorem fujiiII_iff_betaCriticalLine (kernel : MellinFamily) (hrec : IntegerKernelRecursion kernel)
    (hardyLandau : Tendsto (race kernel 1 1) atTop atBot ↔ BetaCriticalLine) :
    (∀ k : ℕ, 1 ≤ k → Tendsto (race kernel 1 k) atTop atBot) ↔ BetaCriticalLine :=
  (fujiiII_iff_first kernel hrec).trans hardyLandau

/-- Main Theorem 2.2 implies Theorem 2.3 for the manuscript's integer
kernels, since the certified bracket places the unit exponent below α. -/
theorem integerSlice_of_exponentialSlice (kernel : MellinFamily) {α : ℝ}
    (hα : 1 ≤ α) (hslice : ExponentialSlice kernel α)
    (hexp : ∀ t > 0, kernel.K 1 1 t = Real.exp (-t))
    (hrec : IntegerKernelRecursion kernel) : IntegerSlice kernel :=
  integerSlice_of_first_order kernel hexp hrec (hslice.1 1 zero_lt_one hα)

end
end FujiiPaper
