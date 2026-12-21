import BetaContours
import Mathlib.Analysis.Complex.AbsMax

open Set Filter Metric
open scoped Topology ComplexConjugate
namespace FujiiPaper
noncomputable section

private theorem factor_one_zero {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (a : ℂ) (m : ℕ) (h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^m * g z) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z, f z = (z-a)^m * g z := by
  classical
  obtain ⟨v, hv, he⟩ := h
  let g := fun z : ℂ => if z = a then v a else f z / (z-a)^m
  have hnear : g =ᶠ[𝓝 a] v := by
    filter_upwards [he] with z hz
    by_cases hza : z = a
    · simp [g, hza]
    · simp [g, hza, hz, pow_ne_zero m (sub_ne_zero.mpr hza)]
  refine ⟨g, fun z => ?_, fun z => ?_⟩
  · rcases eq_or_ne z a with rfl | hza
    · exact hv.congr hnear.symm
    · apply ((hf z).div ((analyticAt_id.sub analyticAt_const).pow m)
        (pow_ne_zero m (sub_ne_zero.mpr hza))).congr
      filter_upwards [eventually_ne_nhds hza] with w hw
      simp [g, hw]
  · rcases eq_or_ne z a with rfl | hza
    · simpa [g] using he.self_of_nhds
    · simp [g, hza, mul_comm ((z-a)^m), pow_ne_zero m (sub_ne_zero.mpr hza)]

private theorem factor_finite_zeros (S : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hm : ∀ a ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^(m a) * g z) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      ∀ z, f z = (∏ a ∈ S, (z-a)^(m a)) * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg, he⟩ := factor_one_zero hf a (m a) (hm a (Finset.mem_insert_self ..))
    have hrest (b : ℂ) (hb : b ∈ S) : ∃ v : ℂ → ℂ, AnalyticAt ℂ v b ∧
        ∀ᶠ z in 𝓝 b, g z = (z-b)^(m b) * v z := by
      obtain ⟨v, hv, hlocal⟩ := hm b (Finset.mem_insert_of_mem hb)
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      refine ⟨fun z => v z / (z-a)^(m a),
        hv.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.mpr hba)), ?_⟩
      filter_upwards [hlocal, eventually_ne_nhds hba] with z hz hza
      have h := (he z).symm.trans hz
      field_simp [pow_ne_zero (m a) (sub_ne_zero.mpr hza)]
      linear_combination h
    obtain ⟨v, hv, hv'⟩ := ih g hg hrest
    refine ⟨v, hv, fun z => ?_⟩
    rw [he, hv', Finset.prod_insert ha, mul_assoc]

/-- Dividing out the exact beta multiplicities removes every selected zero,
including at the centre of its own removable singularity. -/
theorem beta_factor_exact (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, dirichletBeta z = (∏ a ∈ S, (z-a)^betaMultiplicity a)*g z) ∧
      ∀ z, g z = 0 ↔ dirichletBeta z = 0 ∧ z ∉ S := by
  classical
  have hlocal (a : ℂ) := (dirichletBeta_entire a).analyticOrderAt_ne_top.mp (dirichletBeta_order_finite a)
  obtain ⟨g,hg,he⟩ := factor_finite_zeros S betaMultiplicity dirichletBeta dirichletBeta_entire (by
    intro a _
    obtain ⟨v,hv,_,h⟩ := hlocal a
    exact ⟨v,hv,h⟩)
  refine ⟨g,hg,he,fun a => ?_⟩
  by_cases ha : a ∈ S
  · obtain ⟨v,hv,hvn,h⟩ := hlocal a
    let p := fun z : ℂ => ∏ b ∈ S.erase a, (z-b)^betaMultiplicity b
    have hp : Continuous p := by unfold p; fun_prop
    have hf : (fun z => p z*g z) =ᶠ[𝓝[≠] a] v := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
      have hmul := (he z).symm.trans (show dirichletBeta z = (z-a)^betaMultiplicity a * v z from hz)
      rw [← Finset.prod_erase_mul S (fun b => (z-b)^betaMultiplicity b) ha] at hmul
      apply mul_left_cancel₀ (pow_ne_zero (betaMultiplicity a) (sub_ne_zero.mpr hza))
      change (z-a)^betaMultiplicity a * (p z * g z) = _
      simpa only [p, mul_left_comm, mul_comm, mul_assoc] using hmul
    have hlim : p a*g a = v a := tendsto_nhds_unique
      ((hp.continuousAt.mul (hg a).continuousAt).continuousWithinAt.tendsto.congr' hf)
      (hv.continuousAt.continuousWithinAt.tendsto)
    have hgn : g a ≠ 0 := by intro hzero; exact hvn (by rw [← hlim,hzero,mul_zero])
    simp [ha,hgn]
  · have hprod : (∏ b ∈ S, (a-b)^betaMultiplicity b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun b hb => pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha (h ▸ hb))))
    rw [he a]
    simp [ha,hprod]

/-- A finite Jensen inequality with all multiplicities prescribed by local
analytic factors. The boundary bound applies on the unit circle. -/
theorem disk_zero_product_bound (S : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) {M : ℝ} (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M)
    (hm : ∀ a ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^(m a) * g z) :
    ‖f 0‖ ≤ (∏ a ∈ S, ‖a‖^(m a)) * M := by
  classical
  obtain ⟨g, hg, he⟩ := factor_finite_zeros S m f hf hm
  let F := fun z : ℂ => (∏ a ∈ S, (1-conj a*z)^(m a)) * g z
  have hdiff : Differentiable ℂ F := by
    apply Differentiable.mul _ (fun z => (hg z).differentiableAt)
    fun_prop
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖F z‖ ≤ M := by
    have hc : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hh (a : ℂ) : ‖1-conj a*z‖ = ‖z-a‖ := by
      rw [show 1-conj a*z = z * conj (z-a) by rw [map_sub, mul_sub, hc, mul_comm z], norm_mul, hz]
      rw [Complex.norm_conj, one_mul]
    have h := hM z hz
    rw [he z] at h
    simpa [F, norm_mul, norm_prod, norm_pow, hh] using h
  have h0 : ‖F 0‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0:ℂ) 1) isBounded_ball hdiff.diffContOnCl
    · rw [frontier_ball _ one_ne_zero]
      intro z hz
      exact hb z (by simpa [Metric.mem_sphere] using hz)
    · exact subset_closure (mem_ball_self zero_lt_one)
  have hg₀ : ‖g 0‖ ≤ M := by simpa [F] using h0
  rw [he 0, norm_mul, norm_prod]
  simp only [zero_sub, norm_pow, norm_neg]
  exact mul_le_mul_of_nonneg_left hg₀ (Finset.prod_nonneg (fun _ _ => by positivity))

/-- A disk estimate directly for finite sets of beta zeros, counting
each chosen point with its actual analytic multiplicity. -/
theorem beta_disk_count_bound (S : Finset ℂ) (c : ℂ) {R q M : ℝ}
    (hR : 0 < R) (hq : 0 < q) (hq' : q < 1) (hc : dirichletBeta c ≠ 0)
    (hin : ∀ a ∈ S, ‖a-c‖ ≤ q*R)
    (hM : ∀ z : ℂ, ‖z-c‖ = R → ‖dirichletBeta z‖ ≤ M) :
    ((∑ a ∈ S, betaMultiplicity a : ℕ) : ℝ) * (-Real.log q) ≤
      Real.log M - Real.log ‖dirichletBeta c‖ := by
  classical
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let e : ℂ ↪ ℂ := ⟨fun z => (z-c)/R, fun x y he =>
    sub_left_injective (div_left_inj' hR' |>.mp he)⟩
  let f := fun z : ℂ => dirichletBeta (c + R*z)
  let m := fun z : ℂ => betaMultiplicity (c + R*z)
  have he (a : ℂ) : c + R*(e a) = a := by
    change c + R*((a-c)/R) = a
    field_simp [hR'] <;> ring
  have haff (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => c+R*w) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hf (z : ℂ) : AnalyticAt ℂ f z := (dirichletBeta_entire _).comp (haff z)
  have hbound (z : ℂ) (hz : ‖z‖ = 1) : ‖f z‖ ≤ M := by
    apply hM
    simp [norm_mul, hz, Complex.norm_of_nonneg hR.le, hR.le]
  have hfactor (a : ℂ) (_ : a ∈ S.map e) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^(m a) * g z := by
    obtain ⟨g,hg,_,h⟩ := (dirichletBeta_entire (c+R*a)).analyticOrderAt_ne_top.mp
      (dirichletBeta_order_finite _)
    have hag : AnalyticAt ℂ (fun z : ℂ => g (c+R*z)) a :=
      AnalyticAt.comp (f := fun z : ℂ => c+R*z) hg (haff a)
    refine ⟨fun z => (R:ℂ)^(m a)*g (c+R*z), analyticAt_const.mul hag, ?_⟩
    filter_upwards [(haff a).continuousAt.tendsto.eventually h] with z hz
    change dirichletBeta (c+R*z) = _ 
    rw [hz]
    change (c+R*z-(c+R*a))^(m a) * _ = _
    rw [show c+(R:ℂ)*z-(c+R*a) = (z-a)*R by ring, mul_pow, mul_assoc]
  have h := disk_zero_product_bound (S.map e) m f hf hbound hfactor
  simp only [Finset.prod_map, f, mul_zero, add_zero, m, he] at h
  have hmpos : 0 < M := by
    by_contra! hneg
    exact (not_le_of_gt (norm_pos_iff.mpr hc)) (h.trans (mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg (fun _ _ => by positivity)) hneg))
  have hprod : (∏ a ∈ S, ‖e a‖^betaMultiplicity a) ≤ q^(∑ a ∈ S, betaMultiplicity a) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro a ha
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖(a-c)/(R:ℂ)‖ ≤ q
    rw [norm_div, Complex.norm_of_nonneg hR.le, div_le_iff₀ hR]
    exact hin a ha
  have hlog := Real.log_le_log (norm_pos_iff.mpr hc)
    (h.trans (mul_le_mul_of_nonneg_right hprod hmpos.le))
  rw [Real.log_mul (pow_pos hq _).ne' hmpos.ne', Real.log_pow] at hlog
  linarith

end
end FujiiPaper
