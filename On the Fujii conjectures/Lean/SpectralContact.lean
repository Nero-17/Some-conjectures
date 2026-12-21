import SpectralAveraging

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

private def betaOrbitSubgroup : Subgroup (CriticalBetaZero → Circle) where
  carrier := range betaPhaseOrbit
  one_mem' := ⟨0, by ext ρ; simp [betaPhaseOrbit]⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,betaPhaseOrbit_add x y⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨-x,?_⟩
    funext ρ
    simp [betaPhaseOrbit,Circle.exp_neg]

private theorem betaPhaseOrbit_continuous : Continuous betaPhaseOrbit := by
  apply continuous_pi
  intro ρ
  exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem betaPhaseTranslate_hits_negative (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) {z} (hz : z ∈ betaPhaseSpace) :
    ∃ y : ℝ, betaTorusProfile kernel a r (z * betaPhaseOrbit y) < 0 := by
  obtain ⟨y,hy⟩ := betaRaceProfile_exists_negative kernel ha hr
  have h1 : z ∈ betaOrbitSubgroup.topologicalClosure := hz
  have h2 : betaPhaseOrbit y ∈ betaOrbitSubgroup.topologicalClosure := subset_closure ⟨y,rfl⟩
  have hw : z⁻¹ * betaPhaseOrbit y ∈ closure (range betaPhaseOrbit) :=
    betaOrbitSubgroup.topologicalClosure.mul_mem (betaOrbitSubgroup.topologicalClosure.inv_mem h1) h2
  let U := {w | betaTorusProfile kernel a r (z*w) < 0}
  have ho : IsOpen U := isOpen_lt ((betaTorusProfile_continuous kernel ha hr).comp
    (continuous_const.mul continuous_id)) continuous_const
  have hu : z⁻¹ * betaPhaseOrbit y ∈ U := by
    simpa [U,betaTorusProfile_orbit] using hy
  obtain ⟨w,hwU,v,rfl⟩ := (mem_closure_iff.mp hw) U ho hu
  exact ⟨v,hwU⟩

/-- A nonpositive spectral maximum becomes strictly negative at every larger order. -/
theorem betaProfileMaximum_strict_after (kernel : MellinFamily) {a r s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hrs : r < s) (h : betaProfileMaximum kernel a r ≤ 0) :
    betaProfileMaximum kernel a s < 0 := by
  let q := s-r
  have hq : 0 < q := sub_pos.mpr hrs
  have he : r+q = s := by dsimp [q]; ring
  obtain ⟨z,hz,hm,_⟩ := betaProfileMaximum_attained kernel ha (hr.trans hrs)
  obtain ⟨_,_,_,hub⟩ := betaProfileMaximum_attained kernel ha hr
  let F := fun t : ℝ => betaTorusProfile kernel a r (z * betaPhaseOrbit (Real.log t))
  let W := fun t : ℝ => kernel.K a q t * t^((1/2:ℝ)-1)
  have hn (t : ℝ) : F t ≤ 0 := by
    apply (hub _ _).trans h
    exact betaOrbitSubgroup.topologicalClosure.mul_mem hz (show betaPhaseOrbit (Real.log t) ∈ betaPhaseSpace from subset_closure ⟨_,rfl⟩)
  have hw {t : ℝ} (ht : 0 < t) : 0 < W t :=
    mul_pos (kernel.positive _ _ _ ha hq ht) (Real.rpow_pos_of_pos ht _)
  obtain ⟨hi,hval⟩ := betaTorusProfile_add_order kernel ha hr hq z
  have hi' : IntegrableOn (fun t => -(W t * F t)) (Ioi 0) := hi.neg
  have hp : 0 < ∫ t in Ioi (0:ℝ), -(W t * F t) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi').mpr
    · obtain ⟨y,hy⟩ := betaPhaseTranslate_hits_negative kernel ha hr hz
      have ht := Real.exp_pos y
      have hc : ContinuousAt F (Real.exp y) :=
        (betaTorusProfile_continuous kernel ha hr).continuousAt.comp (continuousAt_const.mul
          (betaPhaseOrbit_continuous.continuousAt.comp (Real.continuousAt_log ht.ne')))
      have hf : F (Real.exp y) < 0 := by simpa [F] using hy
      obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp ((lt_mem_nhds ht).and (hc.eventually_lt continuousAt_const hf))
      apply lt_of_lt_of_le (ho.measure_pos volume ⟨_,hx⟩) (measure_mono ?_)
      intro t hv
      obtain ⟨ht',hf'⟩ := hV hv
      exact ⟨(neg_pos.mpr (mul_neg_of_pos_of_neg (hw ht') hf')).ne', ht'⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw ht).le (hn t))
  rw [integral_neg] at hp
  rw [hm,← he,hval]
  exact neg_pos.mp hp

theorem betaProfileMaximum_unique_zero (kernel : MellinFamily) {a r s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h1 : betaProfileMaximum kernel a r = 0) (h2 : betaProfileMaximum kernel a s = 0) :
    r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact False.elim ((betaProfileMaximum_strict_after kernel ha hr h h1.le).ne h2)
  · exact h
  · exact False.elim ((betaProfileMaximum_strict_after kernel ha hs h h2.le).ne h1)

/-- A single positive phase witness yields a unique transition order and
determines the arithmetic behaviour on both open sides. -/
theorem race_transition_of_positive_profile (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < betaRaceProfile kernel a r y) :
    ∃ q : ℝ, r < q ∧ betaProfileMaximum kernel a q = 0 ∧
      (∀ s : ℝ, 0 < s → betaProfileMaximum kernel a s = 0 → s = q) ∧
      (∀ s : ℝ, 0 < s → s < q → Oscillates (race kernel a s)) ∧
      (∀ s : ℝ, q < s → Tendsto (race kernel a s) atTop atBot) := by
  obtain ⟨q,hrq,hq⟩ := exists_contact_order_of_positive_profile kernel ha hr hy
  have hqpos := hr.trans hrq
  refine ⟨q,hrq,hq,fun s hs h => betaProfileMaximum_unique_zero kernel ha hs hqpos h hq,?_,?_⟩
  · intro s hs hsq
    apply race_oscillates_of_maximum_pos kernel hRH ha hs
    by_contra! hn
    exact (betaProfileMaximum_strict_after kernel ha hs hsq hn).ne hq
  · intro s hqs
    exact race_atBot_of_maximum_neg kernel hRH ha (hqpos.trans hqs)
      (betaProfileMaximum_strict_after kernel ha hqpos hqs hq.le)

end
end FujiiPaper
