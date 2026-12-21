import HigherPowers
import MellinUniqueness

open Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

private theorem order_convolution_continuous (kernel : MellinFamily) {a r q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) :
    ContinuousOn (fun z : ℝ => ∫ v in Ioi (0:ℝ), kernel.K a q v * kernel.K a r (z/v) / v) (Ioi 0) := by
  obtain ⟨C,hC,hb⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := r) hr zero_lt_one
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hnear := lt_mem_nhds (show x/2 < x by change 0 < x at hx; linarith)
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun v : ℝ => (C/(x/2)) * kernel.K a q v)
  · filter_upwards [hnear] with z hz
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((kernel.continuousOn _ _ ha hq).mul ((kernel.continuousOn _ _ ha hr).comp
      (continuousOn_const.div continuous_id.continuousOn (fun v hv => hv.ne'))
      (fun v hv => div_pos ((half_pos hx).trans hz) hv))).div continuous_id.continuousOn (fun v hv => hv.ne')
  · filter_upwards [hnear] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hx' : 0 < x := hx
    have hz' : 0 < z := (half_pos hx).trans hz
    have h := hb a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ (z/v) 0 (div_pos hz' hv)
    have hk := kernel.positive _ _ _ ha hr (div_pos hz' hv)
    have hw := kernel.positive _ _ _ ha hq hv
    simp [Complex.norm_of_nonneg hk.le,Real.rpow_neg_one] at h
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hw.le hk.le) hv.le)]
    calc
      _ ≤ kernel.K a q v * (C * (v/z)) / v := by gcongr <;> first | exact hv'.le | exact (le_abs_self _).trans h | exact half_pos hx'
      _ = (C/z)*kernel.K a q v := by field_simp [hv'.ne',hz'.ne']
      _ ≤ _ := by gcongr <;> first | exact hv'.le | exact (le_abs_self _).trans h | exact half_pos hx'
  · have hi := (kernel.moments a q 1 ha hq zero_lt_one).1
    simp only [sub_self,Real.rpow_zero,mul_one] at hi
    exact hi.const_mul _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hc := (kernel.continuousOn _ _ ha hr).continuousAt
      (isOpen_Ioi.mem_nhds (show x/v ∈ Ioi (0:ℝ) from div_pos (show 0 < x from hx) (show 0 < v from hv)))
    exact ((continuousAt_const.mul (hc.comp (f := fun z : ℝ => z/v) (continuousAt_id.div_const v))).div_const v).tendsto

private theorem order_convolution_product (kernel : MellinFamily) {a r q s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => kernel.K a q p.1 *
      (kernel.K a r (p.2/p.1) * p.2^(s-1) / p.1))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let m : Measure ℝ := volume.restrict (Ioi 0)
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => kernel.K a q p.1 *
      (kernel.K a r (p.2/p.1) * p.2^(s-1) / p.1)) (m.prod m) := by
    dsimp [m]
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
    apply ContinuousOn.mul ((kernel.continuousOn _ _ ha hq).comp continuous_fst.continuousOn (fun p hp => hp.1))
    apply ContinuousOn.div _ continuous_fst.continuousOn (fun p hp => hp.1.ne')
    exact (((kernel.continuousOn _ _ ha hr).comp
      (continuous_snd.continuousOn.div continuous_fst.continuousOn (fun p hp => hp.1.ne'))
      (fun p hp => show 0 < p.2/p.1 from div_pos hp.2 hp.1)).mul
        (continuous_snd.continuousOn.rpow_const (fun p hp => Or.inl hp.2.ne')))
  refine (integrable_prod_iff hm).2 ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [scaled_kernel_mellin kernel ha hr hs hv]
    exact (mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hs ha)) ha) _)).ne'
  · apply ((kernel.moments a q s ha hq hs).1.mul_const ((Real.Gamma (s/a)/a)^r)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have he : (∫ t in Ioi (0:ℝ), ‖kernel.K a q v * (kernel.K a r (t/v) * t^(s-1) / v)‖) =
        ∫ t in Ioi (0:ℝ), kernel.K a q v * (kernel.K a r (t/v) * t^(s-1) / v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact Real.norm_of_nonneg (mul_nonneg (kernel.positive _ _ _ ha hq hv).le
        (div_nonneg (mul_nonneg (kernel.positive _ _ _ ha hr (div_pos ht hv)).le (Real.rpow_pos_of_pos ht _).le) hv.le))
    change _ = ∫ t in Ioi (0:ℝ), ‖kernel.K a q v * (kernel.K a r (t/v) * t^(s-1) / v)‖
    rw [he,integral_const_mul,scaled_kernel_mellin kernel ha hr hs hv]
    ring

/-- The physical positive kernels form a multiplicative convolution
semigroup at every positive real order. -/
theorem kernel_fractional_convolution (kernel : MellinFamily) {a r q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) :
    EqOn (kernel.K a (r+q))
      (fun z : ℝ => ∫ v in Ioi (0:ℝ), kernel.K a q v * kernel.K a r (z/v) / v) (Ioi 0) := by
  let G := fun z : ℝ => ∫ v in Ioi (0:ℝ), kernel.K a q v * kernel.K a r (z/v) / v
  have hm (s : ℝ) (hs : 0 < s) : (∫ t in Ioi (0:ℝ), G t * t^(s-1)) =
      (Real.Gamma (s/a)/a)^(r+q) := by
    let f := fun v t : ℝ => kernel.K a q v * (kernel.K a r (t/v) * t^(s-1) / v)
    calc
      _ = ∫ t in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), f v t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [G]
        rw [← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp [f]; ring
      _ = ∫ v in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), f v t :=
        (integral_integral_swap (f := f) (order_convolution_product kernel ha hr hq hs)).symm
      _ = ∫ v in Ioi (0:ℝ), kernel.K a q v * v^(s-1) * (Real.Gamma (s/a)/a)^r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp only [f]
        rw [integral_const_mul,scaled_kernel_mellin kernel ha hr hs hv]
        ring
      _ = _ := by
        rw [integral_mul_const,(kernel.moments a q s ha hq hs).2,
          Real.rpow_add (div_pos (Real.Gamma_pos_of_pos (div_pos hs ha)) ha)]
        ring
  apply positive_density_eq_of_mellin (kernel.continuousOn _ _ ha (add_pos hr hq))
    (order_convolution_continuous kernel ha hr hq)
    (fun t ht => (kernel.positive _ _ _ ha (add_pos hr hq) ht).le)
  · intro t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact div_nonneg (mul_nonneg (kernel.positive _ _ _ ha hq hv).le
      (kernel.positive _ _ _ ha hr (div_pos ht hv)).le) hv.le
  · intro s hs
    have h := hm (s+1) (by linarith)
    rw [add_sub_cancel_right] at h
    have hK := (kernel.moments a (r+q) (s+1) ha (add_pos hr hq) (by linarith)).1
    rw [add_sub_cancel_right] at hK
    refine ⟨hK,Integrable.of_integral_ne_zero (h.trans_ne ?_)⟩
    exact (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos (by linarith) ha)) ha) _).ne'
  · intro s hs
    have he := (kernel.moments a (r+q) (s+1) ha (add_pos hr hq) (by linarith)).2.trans
      (hm (s+1) (by linarith)).symm
    simpa using he

theorem fractional_prime_class_summable (kernel : MellinFamily) {a r X : ℝ} (d : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hX : 0 < X) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p % 4 = d} => kernel.K a r ((p.val:ℝ)/X)) := by
  obtain ⟨C,_,hc⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := r) hr (show (0:ℝ)<2 by norm_num)
  have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C*X^2)).subtype
    {p : ℕ | p.Prime ∧ p % 4 = d}
  apply hs.of_norm_bounded
  intro p
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
  have h := hc a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ ((p.val:ℝ)/X) 0 (div_pos hp hX)
  simp only [neg_zero,Real.exp_zero,mul_one,mul_zero,Complex.norm_real,
    Real.rpow_neg (div_nonneg hp.le hX.le),Real.rpow_two] at h
  exact h.trans_eq (by change C * (((p.val:ℝ)/X)^2)⁻¹ = C*X^2*(1/(p.val:ℝ)^2); field_simp)

/-- The signed prime race at order r+q is a positive weighted average
of the race at order r, at dilated scales. -/
theorem race_fractional_convolution_integrable_eq (kernel : MellinFamily) {a r q X : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) (hX : 0 < X) :
    IntegrableOn (fun v => kernel.K a q v * race kernel a r (X*v) / v) (Ioi 0) ∧
    race kernel a (r+q) X = ∫ v in Ioi (0:ℝ), kernel.K a q v * race kernel a r (X*v) / v := by
  let S := fun (d : ℕ) (s Y : ℝ) => ∑' p : {p : ℕ // p.Prime ∧ p % 4 = d}, kernel.K a s ((p.val:ℝ)/Y)
  have hclass (d : ℕ) (p₀ : {p : ℕ // p.Prime ∧ p % 4 = d}) :
      IntegrableOn (fun v => kernel.K a q v * S d r (X*v) / v) (Ioi 0) ∧
      (∫ v in Ioi (0:ℝ), kernel.K a q v * S d r (X*v) / v) = S d (r+q) X := by
    let term := fun (p : {p : ℕ // p.Prime ∧ p % 4 = d}) (v : ℝ) =>
      kernel.K a q v * kernel.K a r ((p.val:ℝ)/(X*v)) / v
    have hp (p : {p : ℕ // p.Prime ∧ p % 4 = d}) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
    have he (p) : (∫ v in Ioi (0:ℝ), term p v) = kernel.K a (r+q) ((p.val:ℝ)/X) := by
      rw [kernel_fractional_convolution kernel ha hr hq (div_pos (hp p) hX)]
      simp only [term,div_div]
    have hi (p) := Integrable.of_integral_ne_zero ((he p).trans_ne
      (kernel.positive _ _ _ ha (add_pos hr hq) (div_pos (hp p) hX)).ne')
    have hn (p) : (∫ v in Ioi (0:ℝ), ‖term p v‖) = kernel.K a (r+q) ((p.val:ℝ)/X) := by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) (he p)
      intro v hv
      exact Real.norm_of_nonneg (div_nonneg (mul_nonneg (kernel.positive _ _ _ ha hq hv).le
        (kernel.positive _ _ _ ha hr (div_pos (hp p) (mul_pos hX hv))).le) hv.le)
    have hs := fractional_prime_class_summable kernel d ha (add_pos hr hq) hX
    have ht := integral_tsum_of_summable_integral_norm hi (hs.congr fun p => (hn p).symm)
    have H : (∫ v in Ioi (0:ℝ), kernel.K a q v * S d r (X*v) / v) = S d (r+q) X := by
      have ht' := ht.symm.trans (tsum_congr he)
      simpa only [term,div_eq_mul_inv,tsum_mul_right,tsum_mul_left,S] using ht'
    refine ⟨Integrable.of_integral_ne_zero (H.trans_ne ?_),H⟩
    exact (hs.tsum_pos (fun p => (kernel.positive _ _ _ ha (add_pos hr hq) (div_pos (hp p) hX)).le)
      p₀ (kernel.positive _ _ _ ha (add_pos hr hq) (div_pos (hp p₀) hX))).ne'
  have h₁ := hclass 1 ⟨5,by decide⟩
  have h₃ := hclass 3 ⟨3,by decide⟩
  constructor
  · simpa only [S,race,mul_sub,sub_div] using h₁.1.sub h₃.1
  change S 1 (r+q) X - S 3 (r+q) X = ∫ v in Ioi (0:ℝ), kernel.K a q v * (S 1 r (X*v) - S 3 r (X*v)) / v
  simp_rw [mul_sub,sub_div]
  rw [integral_sub h₁.1 h₃.1,h₁.2,h₃.2]

theorem race_fractional_convolution (kernel : MellinFamily) {a r q X : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) (hX : 0 < X) :
    race kernel a (r+q) X = ∫ v in Ioi (0:ℝ), kernel.K a q v * race kernel a r (X*v) / v := by
  exact (race_fractional_convolution_integrable_eq kernel ha hr hq hX).2

theorem global_sign_persists (kernel : MellinFamily) {a r s : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hrs : r ≤ s) (h : ∀ X > 0, race kernel a r X ≤ 0) :
    ∀ X > 0, race kernel a s X ≤ 0 := by
  rcases hrs.eq_or_lt with he | he
  · simpa [← he] using h
  intro X hX
  rw [← show r+(s-r) = s by ring,race_fractional_convolution kernel ha hr (sub_pos.mpr he) hX]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (kernel.positive _ _ _ ha (sub_pos.mpr he) hv).le
    (h _ (mul_pos hX hv))) hv.le

end
end FujiiPaper
