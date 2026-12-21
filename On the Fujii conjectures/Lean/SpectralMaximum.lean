import LargeOrder

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

abbrev CriticalBetaZero := {z : ℂ // z.re = 1/2 ∧ dirichletBeta z = 0}

/-- Closure of the actual phase orbit in the product of circles. -/
def betaPhaseOrbit (y : ℝ) (ρ : CriticalBetaZero) : Circle := Circle.exp (ρ.val.im*y)

def betaPhaseSpace : Set (CriticalBetaZero → Circle) := closure (range betaPhaseOrbit)

def betaTorusProfile (kernel : MellinFamily) (a r : ℝ) (z : CriticalBetaZero → Circle) : ℝ :=
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  Neg.neg (M (1/2)/2 + ∑' ρ, ((betaMultiplicity ρ.val:ℂ)*M ρ.val)*(z ρ:ℂ)).re

theorem betaTorusProfile_continuous (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Continuous (betaTorusProfile kernel a r) := by
  let M := mellin (fun t => (kernel.K a r t:ℂ))
  let c := fun ρ : CriticalBetaZero => (betaMultiplicity ρ.val:ℂ)*M ρ.val
  have h : Continuous (fun z : CriticalBetaZero → Circle => ∑' ρ, c ρ*(z ρ:ℂ)) :=
    continuous_tsum (fun i => continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))
      (beta_profile_coefficients_summable kernel ha hr) (fun i z => by simp [norm_mul,c,M])
  exact (Complex.continuous_re.comp (continuous_const.add h)).neg

theorem betaTorusProfile_orbit (kernel : MellinFamily) (a r y : ℝ) :
    betaTorusProfile kernel a r (betaPhaseOrbit y) = betaRaceProfile kernel a r y := by
  dsimp only [betaTorusProfile,betaRaceProfile,betaPhaseOrbit,Circle.coe_exp]
  simp only [mul_comm Complex.I]

def betaProfileMaximum (kernel : MellinFamily) (a r : ℝ) : ℝ :=
  sSup (range (betaRaceProfile kernel a r))

/-- The supremum defining the spectral sign test is attained on the closure
of the actual orbit, whether or not the ordinates are linearly independent. -/
theorem betaProfileMaximum_attained (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ z ∈ betaPhaseSpace, betaProfileMaximum kernel a r = betaTorusProfile kernel a r z ∧
      ∀ w ∈ betaPhaseSpace, betaTorusProfile kernel a r w ≤ betaProfileMaximum kernel a r := by
  let F := betaTorusProfile kernel a r
  have hc := betaTorusProfile_continuous kernel ha hr
  have hK : IsCompact betaPhaseSpace := isClosed_closure.isCompact
  have hne : betaPhaseSpace.Nonempty := ⟨betaPhaseOrbit 0,subset_closure ⟨0,rfl⟩⟩
  obtain ⟨z,hz,hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have upper (y : ℝ) : betaRaceProfile kernel a r y ≤ F z := by
    rw [← betaTorusProfile_orbit]
    exact hm (subset_closure ⟨y,rfl⟩)
  have hb : BddAbove (range (betaRaceProfile kernel a r)) := ⟨F z,by rintro _ ⟨y,rfl⟩; exact upper y⟩
  have hle : betaProfileMaximum kernel a r ≤ F z := csSup_le (range_nonempty _) (by
    rintro _ ⟨y,rfl⟩; exact upper y)
  have hclosed : IsClosed {w | F w ≤ betaProfileMaximum kernel a r} := isClosed_le hc continuous_const
  have hall : betaPhaseSpace ⊆ {w | F w ≤ betaProfileMaximum kernel a r} := by
    apply closure_minimal _ hclosed
    rintro _ ⟨y,rfl⟩
    change betaTorusProfile kernel a r (betaPhaseOrbit y) ≤ _
    rw [betaTorusProfile_orbit]
    exact le_csSup hb ⟨y,rfl⟩
  exact ⟨z,hz,le_antisymm hle (hall hz),fun w hw => hall hw⟩

theorem race_oscillates_of_maximum_pos (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : 0 < betaProfileMaximum kernel a r) :
    Oscillates (race kernel a r) := by
  by_contra hn
  apply (not_le.mpr h)
  apply csSup_le (range_nonempty _)
  rintro _ ⟨y,rfl⟩
  exact le_of_not_gt fun hp => hn (race_oscillates_of_positive_profile kernel hRH ha hr hp)

theorem race_atBot_of_maximum_neg (kernel : MellinFamily) (hRH : BetaCriticalLine)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : betaProfileMaximum kernel a r < 0) :
    Tendsto (race kernel a r) atTop atBot := by
  obtain ⟨z,hz,he,hm⟩ := betaProfileMaximum_attained kernel ha hr
  apply race_tendsto_atBot_of_profile_margin kernel hRH ha hr (neg_pos.mpr h)
  intro y
  simpa only [neg_neg,betaTorusProfile_orbit] using hm (betaPhaseOrbit y) (subset_closure ⟨y,rfl⟩)

private theorem torusProfile_order_box (kernel : MellinFamily) {a l u : ℝ}
    (ha : 0 < a) (hl : 0 < l) :
    Continuous (fun p : (Icc l u) × (CriticalBetaZero → Circle) =>
      betaTorusProfile kernel a p.1 p.2) := by
  let M := fun (r : ℝ) => mellin (fun t => (kernel.K a r t:ℂ))
  have hM (z : ℂ) (hz : 0 < z.re) : Continuous (fun r : Icc l u => M r z) := by
    obtain ⟨w,_,hw⟩ := kernel_branch_at kernel ha hz
    have he : (fun r : Icc l u => M r z) = fun r : Icc l u => Complex.exp ((r.val:ℂ)*w) :=
      funext fun r => hw r (hl.trans_le r.property.1)
    rw [he]
    fun_prop
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel ha le_rfl (r₁ := u) hl
  let f := fun (ρ : CriticalBetaZero) (p : (Icc l u) × (CriticalBetaZero → Circle)) =>
    ((betaMultiplicity ρ.val:ℂ)*M p.1 ρ.val)*(p.2 ρ:ℂ)
  have hf : Continuous (fun p => ∑' ρ, f ρ p) := by
    refine continuous_tsum ?_ hg ?_
    · intro ρ
      have hz : 0 < ρ.val.re := by rw [ρ.property.1]; norm_num
      dsimp only [f]
      have hcoord : Continuous (fun p : (Icc l u) × (CriticalBetaZero → Circle) => (p.2 ρ:ℂ)) := by fun_prop
      exact (continuous_const.mul ((hM ρ.val hz).comp continuous_fst)).mul hcoord
    · intro ρ p
      have h := hbox a ⟨le_rfl,le_rfl⟩ p.1 p.1.property ρ 0 (by simp)
      simp only [Complex.ofReal_zero,sub_zero] at h
      dsimp only [f]
      rw [norm_mul,Circle.norm_coe,mul_one,norm_mul,Complex.norm_natCast]
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [norm_nonneg (deriv (M p.1) ρ.val),norm_nonneg (deriv (deriv (M p.1)) ρ.val)]
  exact (Complex.continuous_re.comp ((((hM (1/2) (by norm_num)).comp continuous_fst).div_const 2).add hf)).neg

theorem betaProfileMaximum_continuous_order (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (betaProfileMaximum kernel a) (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  let J := Icc (r/2) (2*r)
  have hK : IsCompact betaPhaseSpace := isClosed_closure.isCompact
  have h := hK.continuous_sSup (f := fun (q : J) z => betaTorusProfile kernel a q z)
    (torusProfile_order_box kernel ha (by positivity))
  have he (q : J) : sSup (betaTorusProfile kernel a q '' betaPhaseSpace) = betaProfileMaximum kernel a q := by
    obtain ⟨z,hz,he,hm⟩ := betaProfileMaximum_attained kernel ha
      (show 0 < q.val from (by linarith : (0:ℝ)<r/2).trans_le q.property.1)
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ (show betaPhaseSpace.Nonempty from ⟨z,hz⟩))
      rintro _ ⟨w,hw,rfl⟩
      exact hm w hw
    · rw [he]
      exact le_csSup ⟨_,by rintro _ ⟨w,hw,rfl⟩; exact hm w hw⟩ ⟨z,hz,rfl⟩
  have hJ : ContinuousOn (betaProfileMaximum kernel a) J := by
    rw [continuousOn_iff_continuous_restrict]
    exact h.congr (fun q => he q)
  exact (hJ.continuousAt (Icc_mem_nhds (by linarith : r/2 < r) (by linarith))).continuousWithinAt


theorem betaProfileMaximum_large_order_limit (kernel : MellinFamily) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => betaProfileMaximum kernel a r / (Real.Gamma ((1/2)/a)/a)^r)
      atTop (𝓝 (-(1/2:ℝ))) := by
  let b := Real.Gamma ((1/2)/a)/a
  have hb : 0 < b := div_pos (Real.Gamma_pos_of_pos (div_pos (by norm_num) ha)) ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [large_order_profile_uniform kernel ha (ε/2) (by positivity),
    eventually_gt_atTop (0:ℝ)] with r h hr
  have hbr := Real.rpow_pos_of_pos hb r
  have hupper : betaProfileMaximum kernel a r ≤ (ε/2-1/2)*b^r := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact (div_le_iff₀ hbr).mp (by linarith [(abs_lt.mp (h y)).2])
  obtain ⟨z,hz,he,hm⟩ := betaProfileMaximum_attained kernel ha hr
  have hlo := hm (betaPhaseOrbit 0) (subset_closure ⟨0,rfl⟩)
  rw [betaTorusProfile_orbit] at hlo
  change dist (betaProfileMaximum kernel a r / b^r) (-(1/2:ℝ)) < ε
  rw [Real.dist_eq,abs_lt]
  have hlow := div_le_div_of_nonneg_right hlo hbr.le
  have h₀ := (abs_lt.mp (h 0)).1
  change -(ε/2) < betaRaceProfile kernel a r 0/b^r + 1/2 at h₀
  constructor
  · linarith only [h₀,hlow,hε]
  · linarith [(div_le_iff₀ hbr).mpr hupper]

/-- Any positive phase witness is separated from the large-order negative
region by a real order at which the spectral maximum is exactly zero. -/
theorem exists_contact_order_of_positive_profile (kernel : MellinFamily) {a r y : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hy : 0 < betaRaceProfile kernel a r y) :
    ∃ q : ℝ, r < q ∧ betaProfileMaximum kernel a q = 0 := by
  obtain ⟨z,hz,he,hm⟩ := betaProfileMaximum_attained kernel ha hr
  have h := hm (betaPhaseOrbit y) (subset_closure ⟨y,rfl⟩)
  rw [betaTorusProfile_orbit] at h
  have hp := hy.trans_le h
  have hevent := (betaProfileMaximum_large_order_limit kernel ha).eventually_lt_const
    (show -(1/2:ℝ) < 0 by norm_num)
  obtain ⟨R,hR,hn⟩ := ((eventually_gt_atTop r).and hevent).exists
  have hn' : betaProfileMaximum kernel a R < 0 := by
    have hb := Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos
      (div_pos (by norm_num : (0:ℝ)<1/2) ha)) ha) R
    by_contra! hnon
    exact (not_lt_of_ge (div_nonneg hnon hb.le)) hn
  have hc := (betaProfileMaximum_continuous_order kernel ha).mono
    (show Icc r R ⊆ Ioi 0 from fun q hq => hr.trans_le hq.1)
  obtain ⟨q,hq,hzq⟩ := intermediate_value_Icc' hR.le hc (show 0 ∈
    Icc (betaProfileMaximum kernel a R) (betaProfileMaximum kernel a r) from ⟨hn'.le,hp.le⟩)
  exact ⟨q,lt_of_le_of_ne hq.1 (fun he => by subst q; linarith),hzq⟩


end
end FujiiPaper
