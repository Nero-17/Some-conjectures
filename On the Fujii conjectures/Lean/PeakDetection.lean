import LaplaceTests

open Set Filter MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

theorem race_continuous_scale (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContinuousOn (race kernel a r) (Ioi 0) := by
  intro X hX
  have hX' : 0 < X := hX
  let J := Icc (X/2) (2*X)
  obtain ⟨C,hC,hb⟩ := scaled_kernel_bound_box kernel ha le_rfl (r₁ := r) hr (show (0:ℝ)<2 by norm_num)
  have hc (d : ℕ) : Continuous (fun s : J => ∑' p : {p : ℕ // p.Prime ∧ p % 4 = d}, kernel.K a r ((p.val:ℝ)/s)) := by
    let P := {p : ℕ // p.Prime ∧ p % 4 = d}
    have hp (p : P) : 0 < (p.val:ℝ) := by exact_mod_cast p.property.1.pos
    have hs (s : J) : 0 < s.val := (half_pos hX').trans_le s.property.1
    have hsum := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C*(2*X)^2)).subtype
      {p : ℕ | p.Prime ∧ p % 4 = d}
    refine continuous_tsum ?_ hsum ?_
    · intro p
      exact (kernel.continuousOn _ _ ha hr).comp_continuous
        (continuous_const.div continuous_subtype_val fun s => (hs s).ne') (fun s => div_pos (hp p) (hs s))
    · intro p s
      have h := hb a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ ((p.val:ℝ)/s) 0 (div_pos (hp p) (hs s))
      simp only [neg_zero,Real.exp_zero,mul_one,mul_zero,Complex.norm_real,
        Real.rpow_neg (div_nonneg (hp p).le (hs s).le),Real.rpow_two] at h
      change _ ≤ C*(2*X)^2*(1/(p.val:ℝ)^2)
      calc
        _ ≤ _ := h
        _ = C*s.val^2*(1/(p.val:ℝ)^2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hs s).le (by positivity)).mpr s.property.2) hC) (by positivity)
  have hJ : ContinuousOn (race kernel a r) J := continuousOn_iff_continuous_restrict.mpr ((hc 1).sub (hc 3))
  exact (hJ.continuousAt (Icc_mem_nhds (by linarith : X/2 < X) (by linarith))).continuousWithinAt

/-- A positive test with a separated peak detects the sign of an integrable
continuous density at that peak. -/
theorem nonnegative_at_peak {P D : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hP : Continuous P) (hD : ContinuousAt D u) (hi : IntegrableOn D (Ioi 0))
    (hpn : ∀ t > 0, 0 ≤ P t) (hmax : P u = 1/4)
    (hgap : ∀ δ > 0, ∃ b < 1/4, ∀ t : ℝ, δ ≤ |t-u| → P t ≤ b)
    (hint : ∀ n : ℕ, IntegrableOn (fun t => P t^n * D t) (Ioi 0))
    (htest : ∀ n : ℕ, 0 ≤ ∫ t in Ioi (0:ℝ), P t^n * D t) : 0 ≤ D u := by
  by_contra! hneg
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hD.eventually_lt continuousAt_const hneg)
  obtain ⟨b,hb,hout⟩ := hgap δ hδ
  obtain ⟨c,hbc,hc⟩ := exists_between (max_lt hb (by norm_num : (0:ℝ)<1/4))
  have hcpos : 0 < c := (le_max_right _ _).trans_lt hbc
  have hsign (t : ℝ) (ht : c ≤ P t) : D t < 0 := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    exact lt_of_not_ge fun hd => (hout t hd).not_gt ((le_max_left _ _).trans_lt hbc |>.trans_le ht)
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := fun (n : ℕ) t => min ((P t/c)^n) 1 * D t
  let G := fun t => if c ≤ P t then D t else 0
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((hP.div_const c).pow n).min continuous_const).aestronglyMeasurable.mul hi.1
  have hn (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ ‖D t‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    dsimp only [F]
    rw [norm_mul,Real.norm_of_nonneg (le_min (pow_nonneg (div_nonneg (hpn t ht) hcpos.le) n) zero_le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
  have hfi (n : ℕ) : Integrable (F n) μ := hi.norm.mono' (hm n) (hn n)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    by_cases h : c ≤ P t
    · have hpow (n : ℕ) := one_le_pow₀ ((one_le_div hcpos).mpr h) (n := n)
      simpa [F,G,h,min_eq_right (hpow _)] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => D t) atTop (𝓝 (D t)))
    · have H := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hpn t ht) hcpos.le) ((div_lt_one hcpos).mpr (lt_of_not_ge h))
      simpa [F,G,h] using (H.min (tendsto_const_nhds (x := (1:ℝ)))).mul_const (D t)
  have hpos (n : ℕ) : 0 ≤ ∫ t, F n t ∂μ := by
    have H := integral_mono_ae ((hint n).div_const (c^n)) (hfi n) (show
        ∀ᵐ t ∂μ, P t^n * D t / c^n ≤ F n t from by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      dsimp only [F]
      rw [show P t^n * D t / c^n = (P t/c)^n*D t by rw [div_pow]; ring]
      by_cases h : c ≤ P t
      · exact mul_le_mul_of_nonpos_right (min_le_left _ _) (hsign t h).le
      · rw [min_eq_left (pow_le_one₀ (div_nonneg (hpn t ht) hcpos.le) ((div_le_one hcpos).mpr (le_of_not_ge h)))])
    rw [integral_div] at H
    exact (div_nonneg (htest n) (pow_nonneg hcpos.le _)).trans H
  have htotal := tendsto_integral_of_dominated_convergence (fun t => ‖D t‖) (fun n => hm n) hi.norm hn hlim
  have hgi : Integrable G μ := by
    exact hi.indicator (measurableSet_le measurable_const hP.measurable)
  have hGneg : 0 < ∫ t, -G t ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hgi.neg).mpr
    · let V := Ioi (0:ℝ) ∩ P ⁻¹' Ioi c
      have ho : IsOpen V := isOpen_Ioi.inter (isOpen_Ioi.preimage hP)
      have hV : u ∈ V := ⟨hu,show c < P u by rwa [hmax]⟩
      apply lt_of_lt_of_le (ho.measure_pos volume ⟨u,hV⟩) (measure_mono ?_)
      intro t ht
      have hp : c < P t := ht.2
      exact ⟨show -G t ≠ 0 by simp [G,hp.le,(hsign t hp.le).ne],ht.1⟩
    · exact Eventually.of_forall fun t => by by_cases h : c ≤ P t <;> simp [G,h, (fun hh => (hsign t hh).le)]
  rw [integral_neg] at hGneg
  exact (neg_pos.mp hGneg).not_ge (ge_of_tendsto htotal (Eventually.of_forall hpos))

/-- At every order q+1>1 complete monotonicity is equivalent to
nonpositivity at every scale of the actual prime race at order q. -/
theorem completelyMonotone_iff_predecessor_sign (kernel : MellinFamily) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) :
    CompletelyMonotone (fun z => -race kernel a (q+1) (z^(-1/a))) ↔
      ∀ X > 0, race kernel a q X ≤ 0 := by
  refine ⟨?_,completelyMonotone_of_global_sign kernel ha hq⟩
  intro hcm X hX
  let u := X^a
  have hu : 0 < u := Real.rpow_pos_of_pos hX _
  let h := Real.log 2 / u
  let P := fun t : ℝ => Real.exp (-(h*t))*(1-Real.exp (-(h*t)))
  let D := fun t : ℝ => Real.exp (-t)*(a⁻¹ * -race kernel a q (t^(1/a))/t)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hi : IntegrableOn D (Ioi 0) := by
    simpa only [D,one_mul,mul_div_assoc] using race_laplace_density_integrable kernel ha hq zero_lt_one
  have hc₁ : ContinuousAt (fun t : ℝ => t^(1/a)) u := continuousAt_id.rpow_const (Or.inl hu.ne')
  have hc₂ : ContinuousAt (fun t : ℝ => race kernel a q (t^(1/a))) u :=
    ((race_continuous_scale kernel ha hq).continuousAt (isOpen_Ioi.mem_nhds
      (show 0 < u^(1/a) from Real.rpow_pos_of_pos hu _))).comp (f := fun t : ℝ => t^(1/a)) hc₁
  have hd : ContinuousAt D u := by
    dsimp only [D]
    exact (Real.continuous_exp.continuousAt.comp continuousAt_id.neg).mul
      ((continuousAt_const.mul hc₂.neg).div continuousAt_id hu.ne')
  have hbox (t : ℝ) (ht : 0 < t) : 0 ≤ P t ∧ P t ≤ 1 := by
    have hh : 0 < h := div_pos (Real.log_pos (by norm_num)) hu
    have hle : Real.exp (-(h*t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le ht.le))
    have he := Real.exp_pos (-(h*t))
    exact ⟨mul_nonneg he.le (sub_nonneg.mpr hle),mul_le_one₀ hle (sub_nonneg.mpr hle) (by linarith)⟩
  have hpeak := local_test_peak_gap hu (show (0:ℝ)<1 by norm_num)
  have HD : 0 ≤ D u := by
    apply nonnegative_at_peak hu hP hd hi (fun t ht => (hbox t ht).1) hpeak.1
      (fun δ hδ => (local_test_peak_gap hu hδ).2)
    · intro n
      apply hi.norm.mono' (((hP.pow n).aestronglyMeasurable).mul hi.1)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change ‖P t^n * D t‖ ≤ ‖D t‖
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (hbox t ht).1 n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hbox t ht).1 (hbox t ht).2)
    · exact race_laplace_local_tests kernel ha hq hu hcm
  have he : u^(1/a) = X := by rw [show u = X^a from rfl,← Real.rpow_mul hX.le]; simp [ha.ne']
  dsimp only [D] at HD
  rw [he] at HD
  by_contra! H
  exact HD.not_gt (mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (inv_pos.mpr ha) (neg_lt_zero.mpr H)) hu))

theorem completelyMonotone_iff_globalOrder_of_one_lt (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 1 < r) (hex : ∃ s : ℝ, 0 < s ∧ ∀ X > 0, race kernel a s X ≤ 0) :
    CompletelyMonotone (fun z => -race kernel a r (z^(-1/a))) ↔ 1+globalOrder kernel a ≤ r := by
  have he := (completelyMonotone_iff_predecessor_sign kernel ha (sub_pos.mpr hr)).trans
    (all_scale_nonpositive_iff_globalOrder_le kernel ha hex (sub_pos.mpr hr))
  simpa only [sub_add_cancel] using he.trans (show globalOrder kernel a ≤ r-1 ↔ 1+globalOrder kernel a ≤ r by constructor <;> intro h <;> linarith)

end
end FujiiPaper
