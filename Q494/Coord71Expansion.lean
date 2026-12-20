import Q494.Coord71JetLimit
import Q494.ModularPrincipalStep

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane
noncomputable section

private theorem divide71 {F g : ℂ → ℂ} (ha : AnalyticAt ℂ F 0)
    (hc : ContinuousAt g 0) (he : ∀ᶠ q in 𝓝 (0 : ℂ), F q = q * g q) :
    AnalyticAt ℂ g 0 := by
  obtain ⟨G,hG,h⟩ := principal_divide F ha (by simpa using he.self_of_nhds)
  have hh : G =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q hq eq hne
    exact mul_left_cancel₀ (show q ≠ 0 from hne) (hq.symm.trans eq)
  have hz : G 0 = g 0 := tendsto_nhds_unique
    ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hh)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  apply hG.congr
  filter_upwards [h,he] with q hq eq
  by_cases hn : q = 0
  · exact hn.symm ▸ hz
  exact mul_left_cancel₀ hn (hq.symm.trans eq)

private theorem expansion71 {F : ℂ → ℂ} {a b : ℂ}
    (ha : AnalyticAt ℂ F 0) (hj : Jet71 F a b) :
    Asymptotics.IsBigO atImInfty
      (fun z : UpperHalfPlane =>
        let q := Periodic.qParam 1 (z : ℂ)
        q⁻¹ * F q - (q⁻¹ + a + b*q))
      (fun z => Periodic.qParam 1 (z : ℂ) ^ 2) := by
  obtain ⟨r,hr,r0,er⟩ := hj
  have h1 : AnalyticAt ℂ (fun q => q*r q) 0 := by
    apply divide71 (F := fun q => F q - 1 - a*q)
      ((ha.sub analyticAt_const).sub (analyticAt_const.mul analyticAt_id)) (by fun_prop)
    filter_upwards [er] with q h
    rw [h]
    ring
  have h2 := divide71 h1 hr (Eventually.of_forall fun _ => rfl)
  obtain ⟨G,hG,h⟩ := principal_divide (fun q => r q-b)
    (h2.sub analyticAt_const) (sub_eq_zero.mpr r0)
  let q := fun z : UpperHalfPlane => Periodic.qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  have ht : Tendsto (fun z => G (q z)) atImInfty (𝓝 (G 0)) :=
    hG.continuousAt.tendsto.comp hq
  refine Asymptotics.IsBigO.of_bound (‖G 0‖ + 1) ?_
  filter_upwards [hq.eventually er, hq.eventually h,
    ht.norm.eventually (gt_mem_nhds (lt_add_one ‖G 0‖))] with z hz hgz hb
  change ‖(q z)⁻¹ * F (q z) - ((q z)⁻¹ + a + b*q z)‖ ≤ (‖G 0‖ + 1) * ‖q z ^ 2‖
  have hn : q z ≠ 0 := Complex.exp_ne_zero _
  have he : (q z)⁻¹ * F (q z) - ((q z)⁻¹ + a + b*q z) = G (q z) * q z^2 := by
    rw [hz,sub_eq_iff_eq_add.mp hgz]
    field_simp <;> ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _)

theorem coord71_expansion :
    Asymptotics.IsBigO atImInfty
      (fun z : UpperHalfPlane =>
        let q := Periodic.qParam 1 (z : ℂ)
        quotient ModularForm.eta hRow z - (q⁻¹ - 3 + q))
      (fun z => Periodic.qParam 1 (z : ℂ) ^ 2) ∧
    Asymptotics.IsBigO atImInfty
      (fun z : UpperHalfPlane =>
        let q := Periodic.qParam 1 (z : ℂ)
        sunU z - (q⁻¹ - 2 - 3*q))
      (fun z => Periodic.qParam 1 (z : ℂ) ^ 2) := by
  obtain ⟨e1,e2,e5,e10⟩ := coord71_euler
  have hh := (e1.cube.mul e5).div (e2.mul e10.cube)
  have hu := ((e1.mul e2).div (e5.mul e10)).sq
  norm_num at hh hu
  have h1 := etaEuler_analyticAt_zero (m := 1) (by decide)
  have h2 := etaEuler_analyticAt_zero (m := 2) (by decide)
  have h5 := etaEuler_analyticAt_zero (m := 5) (by decide)
  have h10 := etaEuler_analyticAt_zero (m := 10) (by decide)
  have hz {m : ℕ} {a b : ℂ} (h : Jet71 (fun q => etaEuler q m) a b) :
      etaEuler 0 m = 1 := by
    obtain ⟨_,_,_,he⟩ := h
    simpa using he.self_of_nhds
  constructor
  · have ha := ((h1.pow 3).mul h5).div (h2.mul (h10.pow 3))
      (by simp [hz e2,hz e10])
    simpa only [coord71_h_product,sub_eq_add_neg,one_mul] using expansion71 ha hh
  · have ha := (((h1.mul h2).div (h5.mul h10)) (by simp [hz e5,hz e10])).pow 2
    simpa only [sunU,eta_u_product,sub_eq_add_neg,neg_mul] using expansion71 ha hu

end
end Q494.Modular
