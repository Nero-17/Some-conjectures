import MellinUniqueness
import PrimeMellin

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace FujiiPaper

/-- The holomorphic Mellin transform of the family, built from its density
and normalized on the positive real axis by the manuscript's moments. -/
theorem kernel_mellin_analytic (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} ∧
      (∀ s : ℝ, 0 < s → F s = ((Real.Gamma (s/a)/a)^r : ℝ)) ∧
      ∀ z : ℂ, 0 < z.re → F z = mellin (fun t => (kernel.K a r t : ℂ)) z := by
  let m := volume.restrict (Ioi (0:ℝ))
  let f := kernel.K a r
  let d := fun t => ENNReal.ofReal (f t)
  let μ := m.withDensity d
  have hab : ∀ᵐ t ∂m, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hf : Integrable f m := by simpa [f,m] using (kernel.moments a r 1 ha hr zero_lt_one).1
  have hmeas := hf.aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ t ∂m, d t < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hd (t : ℝ) (ht : 0 < t) : (d t).toReal = f t :=
    ENNReal.toReal_ofReal (kernel.positive a r t ha hr ht).le
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf.2
  have hset : Ioi (-1:ℝ) ⊆ integrableExpSet Real.log μ := by
    intro x hx
    have hi := (kernel.moments a r (x+1) ha hr (by change -1 < x at hx; linarith)).1
    apply (integrable_withDensity_iff_integrable_smul₀' hmeas hfin).mpr
    apply (show Integrable (fun t => f t*t^x) m by simpa [m,f] using hi).congr
    filter_upwards [hab] with t ht
    simp [Real.rpow_def_of_pos ht,mul_comm,ENNReal.toReal_ofReal (kernel.positive a r t ha hr ht).le, f]
  let F := fun z : ℂ => complexMGF Real.log μ (z-1)
  have hA : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := by
    intro z hz
    apply AnalyticAt.comp (g := complexMGF Real.log μ)
    · apply analyticOnNhd_complexMGF
      apply interior_maximal hset isOpen_Ioi
      change -1 < (z-1).re
      simp only [Complex.sub_re,Complex.one_re]
      change 0 < z.re at hz
      linarith
    · fun_prop
  have he (z : ℂ) : F z = mellin (fun t => (f t : ℂ)) z := by
    unfold F complexMGF mellin
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hfin]
    apply integral_congr_ae
    filter_upwards [hab] with t ht
    rw [hd t ht]
    simp only [smul_eq_mul,Complex.real_smul]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0),
      ← Complex.ofReal_log ht.le]
    ring_nf
  refine ⟨F,hA,fun s hs => ?_,fun z _ => he z⟩
  rw [he,mellin,← (kernel.moments a r s ha hr hs).2,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (t:ℂ)^((s:ℂ)-1)*(f t:ℂ) = _
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow (show 0 ≤ t from ht.le)]
  simp [f,mul_comm]

/-- The positive real normalization uniquely determines the Mellin symbol
on the full half-plane. -/
theorem kernel_symbol_unique (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re})
    (hreal : ∀ s : ℝ, 0 < s → G s = ((Real.Gamma (s/a)/a)^r : ℝ)) :
    EqOn G (mellin (fun t => (kernel.K a r t : ℂ))) {z : ℂ | 0 < z.re} := by
  obtain ⟨F,hF,hrF,hm⟩ := kernel_mellin_analytic kernel ha hr
  have hc : Convex ℝ {z : ℂ | 0 < z.re} :=
    (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have he : EqOn G F {z : ℂ | 0 < z.re} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := (1:ℂ))
      hg hF hc.isPreconnected (by norm_num)
    have h : ∃ᶠ x : ℝ in 𝓝[≠] 1, G x = F x := by
      apply Filter.Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx
      exact (hreal x hx).trans (hrF x hx).symm
    rw [frequently_iff_seq_forall] at h ⊢
    obtain ⟨xs,ht,hxs⟩ := h
    refine ⟨fun n => (xs n : ℂ),?_,hxs⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    exact ⟨by simpa using (tendsto_ofReal_iff.mpr ht.1),by simpa using ht.2⟩
  intro z hz
  exact (he hz).trans (hm z hz)

/-- Identification with the explicit Gamma factor for every positive integer order. -/
theorem integer_order_complex_symbol (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t => (kernel.K a k t : ℂ)) z = (Complex.Gamma (z/a)/a)^k := by
  symm
  apply kernel_symbol_unique kernel ha (show (0:ℝ)<k by exact_mod_cast hk) (G := fun s => (Complex.Gamma (s/a)/a)^k) _ _ hz
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    have hpos : 0 < (s/(a:ℂ)).re := by simpa [Complex.div_ofReal_re] using div_pos hs ha
    have hd := Complex.differentiableAt_Gamma (s/a) (fun m he => by
      rw [he] at hpos
      simp at hpos
      exact (not_lt_of_ge (Nat.cast_nonneg m)) hpos)
    exact (((hd.comp s (differentiableAt_id.div_const _)).div_const _).pow k).differentiableWithinAt
  · intro s hs
    simp [← Complex.ofReal_div,Complex.Gamma_ofReal,Complex.ofReal_pow]

/-- Multiplication in the convolution order holds for the actual complex integrals. -/
theorem kernel_mellin_add_order (kernel : MellinFamily) {a r q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : 0 < q) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t => (kernel.K a (r+q) t : ℂ)) z =
      mellin (fun t => (kernel.K a r t : ℂ)) z * mellin (fun t => (kernel.K a q t : ℂ)) z := by
  obtain ⟨F,hF,hFr,hFm⟩ := kernel_mellin_analytic kernel ha hr
  obtain ⟨G,hG,hGr,hGm⟩ := kernel_mellin_analytic kernel ha hq
  rw [← hFm z hz,← hGm z hz]
  symm
  apply kernel_symbol_unique kernel ha (add_pos hr hq) (G := fun s => F s * G s)
    (fun s hs => (hF s hs).mul (hG s hs)) _ hz
  intro s hs
  change F s * G s = _
  rw [hFr s hs,hGr s hs,Real.rpow_add (div_pos (Real.Gamma_pos_of_pos (div_pos hs ha)) ha)]
  exact (Complex.ofReal_mul _ _).symm

/-- A complementary positive order embeds the symbol in a nonvanishing
integer-order product. This proves nonvanishing without choosing a logarithm. -/
theorem kernel_mellin_ne_zero (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {z : ℂ} (hz : 0 < z.re) : mellin (fun t => (kernel.K a r t : ℂ)) z ≠ 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hkp : 0 < k := by exact_mod_cast hr.trans hk
  have h := kernel_mellin_add_order kernel ha hr (sub_pos.mpr hk) hz
  rw [add_sub_cancel,integer_order_complex_symbol kernel ha hkp hz] at h
  have hpos : 0 < (z/(a:ℂ)).re := by simpa [Complex.div_ofReal_re] using div_pos hz ha
  have hn : Complex.Gamma (z/a) ≠ 0 := Complex.Gamma_ne_zero fun m he => by
    rw [he] at hpos
    simp at hpos
    exact (not_lt_of_ge (Nat.cast_nonneg m)) hpos
  intro he
  rw [he,zero_mul] at h
  exact (pow_ne_zero k (div_ne_zero hn (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0))) h

/-- Positivity bounds the complex Mellin integral by its real-axis value. -/
theorem kernel_mellin_norm_bound (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {z : ℂ} (hz : 0 < z.re) : ‖mellin (fun t => (kernel.K a r t : ℂ)) z‖ ≤
      (Real.Gamma (z.re/a)/a)^r := by
  rw [← (kernel.moments a r z.re ha hr hz).2,mellin]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [smul_eq_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht),
    Complex.norm_real,Real.norm_of_nonneg (kernel.positive a r t ha hr ht).le]
  exact mul_comm _ _

/-- After division by the real-axis value, the modulus decreases with order. -/
theorem kernel_mellin_normalized_antitone (kernel : MellinFamily) {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : 0 < z.re) :
    AntitoneOn (fun r : ℝ => ‖mellin (fun t => (kernel.K a r t : ℂ)) z‖ /
      (Real.Gamma (z.re/a)/a)^r) (Ioi 0) := by
  intro r hr q hq hle
  rcases hle.eq_or_lt with h|h
  · rw [h]
  have hd := sub_pos.mpr h
  have hb := kernel_mellin_norm_bound kernel ha hd hz
  have he := kernel_mellin_add_order kernel ha hr hd hz
  rw [add_sub_cancel] at he
  change ‖mellin (fun t => (kernel.K a q t : ℂ)) z‖ / _ ≤ _
  rw [he,norm_mul]
  let b := Real.Gamma (z.re/a)/a
  have hp : 0 < b := div_pos (Real.Gamma_pos_of_pos (div_pos hz ha)) ha
  have he' : b^q = b^r * b^(q-r) := by rw [← Real.rpow_add hp]; congr 1; ring
  change _ / b^q ≤ _ / b^r
  rw [he',mul_div_mul_comm]
  have hratio := (div_le_one (Real.rpow_pos_of_pos hp _)).mpr hb
  exact mul_le_of_le_one_right (by positivity) hratio

end FujiiPaper
