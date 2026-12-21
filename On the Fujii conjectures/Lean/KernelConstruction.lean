import MellinUniqueness

open Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- Unit-exponent densities with the prescribed positive real Mellin moments. -/
def HasGammaMoments (r : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < f t) ∧ ContinuousOn f (Ioi 0) ∧
  ∀ s > 0, (∫ t in Ioi (0:ℝ), f t*t^(s-1)) = Real.Gamma s ^ r

private theorem gamma_moment_power_substitution {r a : ℝ} {f : ℝ → ℝ}
    (hf : HasGammaMoments r f) (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), (a^(1-r)*f (t^a))*t^(s-1)) = (Real.Gamma (s/a)/a)^r := by
  let g := fun u : ℝ => f u*u^(s/a-1)
  have he : (∫ t in Ioi (0:ℝ), (a^(1-r)*f (t^a))*t^(s-1)) =
      (a^r)⁻¹ * ∫ u in Ioi (0:ℝ), g u := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) ha,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp only [g]
    rw [smul_eq_mul,← Real.rpow_mul ht'.le,Real.rpow_sub ha,Real.rpow_one]
    have H : t^(a-1)*t^(a*(s/a-1)) = t^(s-1) := by
      rw [← Real.rpow_add ht']; congr 1; field_simp; ring
    rw [← H]
    ring
  rw [he,show (∫ u in Ioi (0:ℝ), g u) = _ from hf.2.2 _ (div_pos hs ha),
    Real.div_rpow (Real.Gamma_pos_of_pos (div_pos hs ha)).le ha.le]
  ring

/-- Construct all positive exponents from arbitrary unit-exponent densities. -/
def mellinFamilyOfUnitDensities (f : ℝ → ℝ → ℝ)
    (hf : ∀ r > 0, HasGammaMoments r (f r)) : MellinFamily where
  K a r t := a^(1-r)*f r (t^a)
  positive a r t ha hr ht := mul_pos (Real.rpow_pos_of_pos ha _) ((hf r hr).1 _ (Real.rpow_pos_of_pos ht _))
  continuousOn a r ha hr := continuousOn_const.mul ((hf r hr).2.1.comp
    (continuousOn_id.rpow_const fun t ht => Or.inl ht.ne') (fun t ht => Real.rpow_pos_of_pos ht _))
  moments a r s ha hr hs := by
    have h := gamma_moment_power_substitution (hf r hr) ha hs
    exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (Real.rpow_pos_of_pos
      (div_pos (Real.Gamma_pos_of_pos (div_pos hs ha)) ha) _).ne'),h⟩

/-- In every family with the prescribed moments the same power substitution
gives the actual pointwise dependence on the exponent. -/
theorem kernel_power_substitution (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    EqOn (kernel.K a r) (fun t => a^(1-r)*kernel.K 1 r (t^a)) (Ioi 0) := by
  let f := fun q => kernel.K 1 q
  have hf (q : ℝ) (hq : 0 < q) : HasGammaMoments q (f q) :=
    ⟨fun t ht => kernel.positive 1 q t zero_lt_one hq ht,kernel.continuousOn 1 q zero_lt_one hq,
      fun s hs => by simpa [f] using (kernel.moments 1 q s zero_lt_one hq hs).2⟩
  let K := mellinFamilyOfUnitDensities f hf
  apply positive_density_eq_of_mellin (kernel.continuousOn a r ha hr) (K.continuousOn a r ha hr)
    (fun t ht => (kernel.positive a r t ha hr ht).le) (fun t ht => (K.positive a r t ha hr ht).le)
  · intro s hs
    simpa using And.intro (kernel.moments a r (s+1) ha hr (by linarith)).1 (K.moments a r (s+1) ha hr (by linarith)).1
  · intro s hs
    simpa using (kernel.moments a r (s+1) ha hr (by linarith)).2.trans
      (K.moments a r (s+1) ha hr (by linarith)).2.symm

/-- A single extra order is convolution with the exponential density. This
construction uses only the given unit density and its real moments. -/
theorem gammaMoments_add_one {r : ℝ} {f : ℝ → ℝ} (hf : HasGammaMoments r f) :
    HasGammaMoments (r+1) (fun t => ∫ v in Ioi (0:ℝ), f v * (Real.exp (-(t/v))/v)) := by
  let m := volume.restrict (Ioi (0:ℝ))
  have hi : Integrable f m := by
    apply Integrable.of_integral_ne_zero
    have h := hf.2.2 1 zero_lt_one
    have he : (∫ t in Ioi (0:ℝ), f t) = 1 := by simpa using h
    exact he.trans_ne one_ne_zero
  have bound {t v : ℝ} (ht : 0 < t) (hv : 0 < v) : Real.exp (-(t/v))/v ≤ 1/t := by
    rw [Real.exp_neg,div_le_div_iff₀ hv ht]
    have h := Real.add_one_le_exp (t/v)
    have hh : t/v ≤ Real.exp (t/v) := by linarith
    have hh' := (div_le_iff₀ hv).mp hh
    rw [inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hmeas {t : ℝ} : AEStronglyMeasurable (fun v => f v*(Real.exp (-(t/v))/v)) m := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply hf.2.1.mul
    fun_prop (disch := aesop)
  have hb {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
      ‖f v*(Real.exp (-(t/v))/v)‖ ≤ f v*(1/t) := by
    rw [Real.norm_of_nonneg (mul_nonneg (hf.1 v hv).le (div_nonneg (Real.exp_pos _).le hv.le))]
    exact mul_le_mul_of_nonneg_left (bound ht hv) (hf.1 v hv).le
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hint := (hi.mul_const (1/t)).mono' hmeas ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
      (fun v hv => hb ht hv))
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hint).mpr
    · apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from ⟨1,show (0:ℝ)<1 by norm_num⟩)) (measure_mono ?_)
      intro v hv
      exact ⟨(mul_pos (hf.1 v hv) (div_pos (Real.exp_pos _) hv)).ne',hv⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact (mul_pos (hf.1 v hv) (div_pos (Real.exp_pos _) hv)).le
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun v => f v*(1/(x/2)))
    · exact Eventually.of_forall fun _ => hmeas
    · filter_upwards [lt_mem_nhds (show x/2 < x by change 0 < x at hx; linarith)] with t ht
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact (hb ((half_pos hx).trans ht) hv).trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (half_pos hx) ht.le) (hf.1 v hv).le)
    · exact hi.mul_const _
    · exact Eventually.of_forall fun v => (show Continuous (fun t : ℝ => f v*(Real.exp (-(t/v))/v)) by fun_prop).continuousAt.tendsto
  · intro s hs
    let H := fun v t : ℝ => f v * (Real.exp (-(t/v))*t^(s-1)/v)
    have hd (v : ℝ) (hv : 0 < v) : (∫ t in Ioi (0:ℝ), Real.exp (-(t/v))*t^(s-1)/v) = v^(s-1)*Real.Gamma s := by
      let g := fun t : ℝ => Real.exp (-(t/v))*t^(s-1)/v
      have he : (∫ t in Ioi (0:ℝ), v*g (v*t)) = ∫ t in Ioi (0:ℝ), g t := by
        rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hv]; simp [smul_eq_mul,← mul_assoc,hv.ne']
      change (∫ t in Ioi (0:ℝ), g t) = _
      rw [← he,Real.Gamma_eq_integral hs,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [g]
      rw [mul_div_cancel_left₀ _ hv.ne',Real.mul_rpow hv.le ht.le]
      field_simp
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => H p.1 p.2) (m.prod m) := by
      dsimp [m]
      rw [Measure.prod_restrict]
      apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
      apply (hf.2.1.comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      apply ContinuousOn.div _ continuous_fst.continuousOn (fun p hp => hp.1.ne')
      apply ContinuousOn.mul
      · exact Real.continuous_exp.comp_continuousOn ((continuous_snd.continuousOn.div continuous_fst.continuousOn
          (fun p hp => hp.1.ne')).neg)
      · exact continuous_snd.continuousOn.rpow_const (fun p hp => Or.inl hp.2.ne')
    have hnorm {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : ‖H v t‖ = H v t :=
      Real.norm_of_nonneg (mul_nonneg (hf.1 _ hv).le (div_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos ht _).le) hv.le))
    have hprod : Integrable (fun p : ℝ × ℝ => H p.1 p.2) (m.prod m) := by
      apply (integrable_prod_iff hm).mpr
      constructor
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
        exact (Integrable.of_integral_ne_zero ((hd v hv).trans_ne (mul_pos (Real.rpow_pos_of_pos hv _)
          (Real.Gamma_pos_of_pos hs)).ne')).const_mul _
      · have hi' := Integrable.of_integral_ne_zero ((hf.2.2 s hs).trans_ne (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hs) _).ne')
        apply (hi'.mul_const (Real.Gamma s)).congr
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
        change _ = ∫ t in Ioi (0:ℝ), ‖H v t‖
        rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hnorm hv ht)]
        dsimp only [H]
        rw [integral_const_mul,hd v hv]
        ring
    calc
      _ = ∫ t in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), H v t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [← integral_mul_const]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp [H]; ring
      _ = ∫ v in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), H v t := (integral_integral_swap (f := H) hprod).symm
      _ = ∫ v in Ioi (0:ℝ), (f v*v^(s-1))*Real.Gamma s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp only [H]
        rw [integral_const_mul,hd v hv]
        ring
      _ = _ := by rw [integral_mul_const,hf.2.2 s hs,Real.rpow_add (Real.Gamma_pos_of_pos hs),Real.rpow_one]

theorem exponential_hasGammaMoments : HasGammaMoments 1 (fun t => Real.exp (-t)) := by
  refine ⟨fun t _ => Real.exp_pos _,Real.continuous_exp.comp continuous_neg |>.continuousOn,?_⟩
  intro s hs
  simpa [Real.Gamma_eq_integral hs,mul_comm] 

/-- All integer orders exist without any assumption on a fractional kernel. -/
theorem integer_gamma_density_exists (k : ℕ) : ∃ f, HasGammaMoments (k+1:ℕ) f := by
  induction k with
  | zero => exact ⟨_,by simpa using exponential_hasGammaMoments⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,by simpa only [Nat.cast_add,Nat.cast_one] using gammaMoments_add_one hf⟩

/-- Existence of the full two-parameter family reduces exactly to
unit-exponent densities at orders strictly between zero and one. -/
theorem mellinFamily_nonempty_iff_fractional :
    Nonempty MellinFamily ↔ ∀ r : ℝ, 0 < r → r < 1 → ∃ f, HasGammaMoments r f := by
  constructor
  · rintro ⟨kernel⟩ r hr _
    exact ⟨kernel.K 1 r,fun t ht => kernel.positive 1 r t zero_lt_one hr ht,
      kernel.continuousOn 1 r zero_lt_one hr,
      fun s hs => by simpa using (kernel.moments 1 r s zero_lt_one hr hs).2⟩
  · intro h
    have H (n : ℕ) : ∀ r : ℝ, 0 < r → r ≤ n → ∃ f, HasGammaMoments r f := by
      induction n with
      | zero => intro r hr hn; simp at hn; linarith
      | succ n ih =>
        intro r hr hn
        rcases lt_trichotomy r 1 with hl|he|hg
        · exact h r hr hl
        · exact he ▸ ⟨_,exponential_hasGammaMoments⟩
        · obtain ⟨f,hf⟩ := ih (r-1) (sub_pos.mpr hg) (by push_cast at hn; linarith)
          exact ⟨_,by simpa using gammaMoments_add_one hf⟩
    classical
    have hall (r : ℝ) : ∃ f, 0 < r → HasGammaMoments r f := by
      by_cases hr : 0 < r
      · obtain ⟨n,hn⟩ := exists_nat_gt r
        obtain ⟨f,hf⟩ := H n r hr hn.le
        exact ⟨f,fun _ => hf⟩
      · exact ⟨0,fun hp => False.elim (hr hp)⟩
    choose f hf using hall
    exact ⟨mellinFamilyOfUnitDensities f hf⟩

theorem integer_kernel_exists {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ K : ℝ → ℝ, ContinuousOn K (Ioi 0) ∧ (∀ t > 0, 0 < K t) ∧
      ∀ s > 0, IntegrableOn (fun t => K t*t^(s-1)) (Ioi 0) ∧
        (∫ t in Ioi (0:ℝ), K t*t^(s-1)) = (Real.Gamma (s/a)/a)^(k+1) := by
  obtain ⟨f,hf⟩ := integer_gamma_density_exists k
  let r : ℝ := (k+1:ℕ)
  refine ⟨fun t => a^(1-r)*f (t^a),continuousOn_const.mul (hf.2.1.comp
    (continuousOn_id.rpow_const fun t ht => Or.inl ht.ne') (fun t ht => Real.rpow_pos_of_pos ht _)),
    fun t ht => mul_pos (Real.rpow_pos_of_pos ha _) (hf.1 _ (Real.rpow_pos_of_pos ht _)),?_⟩
  intro s hs
  have h := gamma_moment_power_substitution hf ha hs
  have hn := (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hs ha)) ha) r).ne'
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne hn),by simpa only [Real.rpow_natCast] using h⟩

end
end FujiiPaper
