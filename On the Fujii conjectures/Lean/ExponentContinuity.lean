import ArithmeticThreshold

open Set Filter Complex MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- Scaling the exponent reduces its Mellin symbol to the unit-exponent
symbol, with the real normalization fixed by positive Mellin moments. -/
theorem kernel_mellin_scale_exponent (kernel : MellinFamily) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t => (kernel.K a r t:ℂ)) z =
      mellin (fun t => (kernel.K 1 r t:ℂ)) (z/a) / ((a^r:ℝ):ℂ) := by
  obtain ⟨F,hF,hreal,he⟩ := kernel_mellin_analytic kernel zero_lt_one hr
  have hpos {s : ℂ} (hs : 0 < s.re) : 0 < (s/(a:ℂ)).re := by
    simpa [Complex.div_ofReal_re] using div_pos hs ha
  rw [← he _ (hpos hz)]
  symm
  apply kernel_symbol_unique kernel ha hr (G := fun s => F (s/a) / ((a^r:ℝ):ℂ)) _ _ hz
  · intro s hs
    have hd : AnalyticAt ℂ (fun w : ℂ => w/(a:ℂ)) s := analyticAt_id.div_const
    exact ((hF _ (hpos hs)).comp (f := fun w : ℂ => w/(a:ℂ)) hd).div_const
  · intro s hs
    change F ((s:ℂ)/a) / _ = _
    rw [← Complex.ofReal_div,hreal (s/a) (div_pos hs ha),Real.div_rpow
      (Real.Gamma_pos_of_pos (div_pos hs ha)).le ha.le]
    simp

set_option maxHeartbeats 700000 in
theorem kernel_mellin_continuous_exponent (kernel : MellinFamily) {r : ℝ}
    (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun a : ℝ => mellin (fun t => (kernel.K a r t:ℂ)) z) (Ioi 0) := by
  obtain ⟨F,hF,_,he⟩ := kernel_mellin_analytic kernel zero_lt_one hr
  intro a ha
  have hpos {x : ℝ} (hx : 0 < x) : 0 < (z/(x:ℂ)).re := by
    simpa [Complex.div_ofReal_re] using div_pos hz hx
  have hn : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc₁ : ContinuousAt (fun x : ℝ => z/(x:ℂ)) a := continuousAt_const.div (f := fun _ : ℝ => z) (g := fun x : ℝ => (x:ℂ)) Complex.continuous_ofReal.continuousAt hn
  have hc₂ : ContinuousAt (fun x : ℝ => ((x^r:ℝ):ℂ)) a := by
    have hap : 0 < a := ha
    fun_prop (disch := positivity)
  have hc : ContinuousAt (fun x : ℝ => F (z/x) / ((x^r:ℝ):ℂ)) a :=
    ((hF _ (hpos ha)).continuousAt.comp (f := fun x : ℝ => z/(x:ℂ)) hc₁).div hc₂
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne')
  apply hc.continuousWithinAt.congr
  · intro x hx
    rw [kernel_mellin_scale_exponent kernel hx hr hz,he _ (hpos hx)]
  · rw [kernel_mellin_scale_exponent kernel ha hr hz,he _ (hpos ha)]

private theorem torusProfile_exponent_box (kernel : MellinFamily) {r l u : ℝ}
    (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u) :
    Continuous (fun p : (Icc l u) × (CriticalBetaZero → Circle) =>
      betaTorusProfile kernel p.1 r p.2) := by
  let M := fun (a : ℝ) => mellin (fun t => (kernel.K a r t:ℂ))
  have hM (z : ℂ) (hz : 0 < z.re) : Continuous (fun r : Icc l u => M r z) := by
    exact continuousOn_iff_continuous_restrict.mp ((kernel_mellin_continuous_exponent kernel hr hz).mono
      (show Icc l u ⊆ Ioi 0 from fun x hx => hl.trans_le hx.1))
  obtain ⟨g,hg,hbox⟩ := mellin_derivatives_zero_majorant_box kernel hl hlu (r₁ := r) hr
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
      have h := hbox p.1 p.1.property r ⟨le_rfl,le_rfl⟩ ρ 0 (by simp)
      simp only [Complex.ofReal_zero,sub_zero] at h
      dsimp only [f]
      rw [norm_mul,Circle.norm_coe,mul_one,norm_mul,Complex.norm_natCast]
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [norm_nonneg (deriv (M p.1) ρ.val),norm_nonneg (deriv (deriv (M p.1)) ρ.val)]
  exact (Complex.continuous_re.comp ((((hM (1/2) (by norm_num)).comp continuous_fst).div_const 2).add hf)).neg

theorem betaProfileMaximum_continuous_exponent (kernel : MellinFamily) {k : ℝ} (hk : 0 < k) :
    ContinuousOn (fun a => betaProfileMaximum kernel a k) (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  let J := Icc (r/2) (2*r)
  have hK : IsCompact betaPhaseSpace := isClosed_closure.isCompact
  have h := hK.continuous_sSup (f := fun (q : J) z => betaTorusProfile kernel q k z)
    (torusProfile_exponent_box kernel hk (by positivity) (by linarith))
  have he (q : J) : sSup (betaTorusProfile kernel q k '' betaPhaseSpace) = betaProfileMaximum kernel q k := by
    obtain ⟨z,hz,he,hm⟩ := betaProfileMaximum_attained kernel
      (show 0 < q.val from (by linarith : (0:ℝ)<r/2).trans_le q.property.1) hk
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ (show betaPhaseSpace.Nonempty from ⟨z,hz⟩))
      rintro _ ⟨w,hw,rfl⟩
      exact hm w hw
    · rw [he]
      exact le_csSup ⟨_,by rintro _ ⟨w,hw,rfl⟩; exact hm w hw⟩ ⟨z,hz,rfl⟩
  have hJ : ContinuousOn (fun a => betaProfileMaximum kernel a k) J := by
    rw [continuousOn_iff_continuous_restrict]
    exact h.congr (fun q => he q)
  exact (hJ.continuousAt (Icc_mem_nhds (by linarith : r/2 < r) (by linarith))).continuousWithinAt


/-- Continuity of the divergence threshold as a function of the exponent.
The proof compares two fixed orders on either side of the infimum and
also covers a zero infimum. -/
theorem criticalOrder_continuous_exponent (kernel : MellinFamily) (hRH : BetaCriticalLine) :
    ContinuousOn (criticalOrder kernel) (Ioi 0) := by
  have hn (a : ℝ) (ha : 0 < a) : 0 ≤ criticalOrder kernel a :=
    le_csInf (criticalOrder_set_nonempty kernel hRH ha) (fun _ h => h.1.le)
  intro a ha
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb' : b < 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hb'.trans_le (hn x hx)
    obtain ⟨s,hbs,hsc⟩ := exists_between hb
    have hs := (le_of_not_gt hb').trans_lt hbs
    have hp := ((race_on_open_sides_of_criticalOrder kernel hRH ha hs).1 hsc).1
    have hc := (betaProfileMaximum_continuous_exponent kernel hs) a ha
    filter_upwards [self_mem_nhdsWithin,hc.tendsto (lt_mem_nhds hp)] with x hx hpos
    apply hbs.trans_le
    by_contra! h
    exact (not_lt_of_ge (le_of_lt hpos)) ((race_on_open_sides_of_criticalOrder kernel hRH hx hs).2 h).1
  · intro b hb
    obtain ⟨s,hcs,hsb⟩ := exists_between hb
    have hs := (hn a ha).trans_lt hcs
    have hm := ((race_on_open_sides_of_criticalOrder kernel hRH ha hs).2 hcs).1
    have hc := (betaProfileMaximum_continuous_exponent kernel hs) a ha
    filter_upwards [self_mem_nhdsWithin,hc.tendsto (gt_mem_nhds hm)] with x hx hneg
    apply lt_of_le_of_lt _ hsb
    by_contra! h
    exact (not_lt_of_ge (le_of_lt hneg)) ((race_on_open_sides_of_criticalOrder kernel hRH hx hs).1 h).1

end
end FujiiPaper
