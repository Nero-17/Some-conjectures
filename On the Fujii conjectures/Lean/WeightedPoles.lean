import ShiftRectangle

open Set Filter Complex
open scoped Topology
namespace FujiiPaper

/-- Subtracting the constant residues from the weighted integrand gives
one holomorphic remainder across the whole finite pole set. -/
theorem beta_weighted_regular_part {W : ℂ → ℂ} (u : ℂ) (S : Finset ℂ)
    (hW : DifferentiableOn ℂ W {z : ℂ | 0 < z.re})
    (hS : ∀ ρ ∈ S, 0 < (ρ-u).re) :
    ∃ R : ℂ → ℂ,
      (∀ z : ℂ, 0 < z.re → (z+u ∈ S ∨ dirichletBeta (z+u) ≠ 0) →
        DifferentiableAt ℂ R z) ∧
      ∀ z : ℂ, z+u ∉ S → -(logDeriv dirichletBeta (z+u)*W z) =
        (∑ ρ ∈ S, -(betaMultiplicity ρ : ℂ)*W (ρ-u)/(z-(ρ-u))) + R z := by
  classical
  obtain ⟨B,hB,he⟩ := beta_regular_part S
  let D := {z : ℂ | 0 < z.re}
  have ho : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  let R := fun z : ℂ => -(B (z+u)*W z) -
    ∑ ρ ∈ S, (betaMultiplicity ρ : ℂ)*dslope W (ρ-u) z
  refine ⟨R,fun z hz hgood => ?_,fun z hz => ?_⟩
  · have hd := (hB _ hgood).differentiableAt.comp z (differentiableAt_id.add_const u)
    apply (hd.mul (hW.differentiableAt (ho.mem_nhds hz))).neg.sub
    rw [show (fun z => ∑ ρ ∈ S, (betaMultiplicity ρ : ℂ)*dslope W (ρ-u) z) =
        ∑ ρ ∈ S, (fun z => (betaMultiplicity ρ : ℂ)*dslope W (ρ-u) z) by ext z; simp [Finset.sum_apply]]
    apply DifferentiableAt.sum
    intro ρ hρ
    exact ((Complex.differentiableOn_dslope (ho.mem_nhds (hS ρ hρ))).mpr hW).differentiableAt
      (ho.mem_nhds hz) |>.const_mul _
  · change -((deriv dirichletBeta (z+u)/dirichletBeta (z+u))*W z) = _
    rw [he _ hz,add_mul,Finset.sum_mul]
    dsimp only [R]
    suffices h : (∑ ρ ∈ S, (betaMultiplicity ρ : ℂ)/(z+u-ρ)*W z) =
        (∑ ρ ∈ S, (betaMultiplicity ρ : ℂ)*dslope W (ρ-u) z) -
        (∑ ρ ∈ S, -(betaMultiplicity ρ : ℂ)*W (ρ-u)/(z-(ρ-u))) by rw [h]; ring
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hn : z ≠ ρ-u := fun h => hz (by simpa [h] using hρ)
    rw [dslope_of_ne W hn,slope_def_module]
    simp only [smul_eq_mul]
    rw [show z+u-ρ = z-(ρ-u) by ring]
    ring

/-- In a compact window of the right half-plane choose exactly the shifted
beta zeros in that window, with the weight supplied by the actual density. -/
theorem kernel_compact_partial_fractions (kernel : MellinFamily) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) (u y : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.re) :
    ∃ (S : Finset ℂ) (R : ℂ → ℂ),
      (∀ ρ, ρ ∈ S ↔ ρ-u ∈ K ∧ dirichletBeta ρ = 0) ∧
      AnalyticOnNhd ℂ R K ∧
      ∀ z ∈ K, dirichletBeta (z+u) ≠ 0 → shiftedKernelIntegrand kernel a r u y z =
        (∑ ρ ∈ S, -(betaMultiplicity ρ : ℂ) *
          (mellin (fun t => (kernel.K a r t : ℂ)) (ρ-u)*Complex.exp ((ρ-u)*y)) /
          (z-(ρ-u))) + R z := by
  classical
  let K' := (fun z : ℂ => z+(u:ℂ)) '' K
  have hf := beta_zeros_finite_on_compact (K := K') (hK.image (show Continuous (fun z : ℂ => z+(u:ℂ)) by fun_prop))
  let S := hf.toFinset
  have hS (ρ : ℂ) : ρ ∈ S ↔ ρ-u ∈ K ∧ dirichletBeta ρ = 0 := by
    rw [show S = hf.toFinset from rfl,hf.mem_toFinset]
    change (_ ∧ _) ↔ _
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      exact ⟨by simpa using hz,h⟩
    · rintro ⟨hk,h⟩
      exact ⟨⟨ρ-u,hk,sub_add_cancel ..⟩,h⟩
  let W := fun z : ℂ => mellin (fun t => (kernel.K a r t : ℂ)) z * Complex.exp (z*y)
  obtain ⟨F,hF,_,hm⟩ := kernel_mellin_analytic kernel ha hr
  have hW : DifferentiableOn ℂ W {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.mul _ (by fun_prop)
    exact (hF.differentiableOn).congr (fun z hz => (hm z hz).symm)
  obtain ⟨R,hR,he⟩ := beta_weighted_regular_part (u:ℂ) S hW (fun ρ hρ => hpos _ ((hS ρ).mp hρ).1)
  refine ⟨S,R,hS,?_,fun z _ hz => ?_⟩
  · intro z hz
    have hb : ∀ᶠ w : ℂ in 𝓝 z, w+u ∈ S ∨ dirichletBeta (w+u) ≠ 0 := by
      by_cases hzero : dirichletBeta (z+u) = 0
      · have hmem := (hS (z+u)).mpr ⟨by simpa using hz,hzero⟩
        have hn := (dirichletBeta_entire (z+u)).eventually_eq_zero_or_eventually_ne_zero
        have hpun : ∀ᶠ w in 𝓝[≠] (z+(u:ℂ)), dirichletBeta w ≠ 0 :=
          hn.resolve_left (fun h => dirichletBeta_order_finite _ (analyticOrderAt_eq_top.mpr h))
        have hnear := eventually_nhdsWithin_iff.mp hpun
        have ht : Tendsto (fun w : ℂ => w+u) (𝓝 z) (𝓝 (z+u)) := (show Continuous (fun w : ℂ => w+(u:ℂ)) by fun_prop).continuousAt
        filter_upwards [ht.eventually hnear] with w hw
        by_cases h : w+u = z+u
        · exact Or.inl (h ▸ hmem)
        · exact Or.inr (hw h)
      · have ht : ContinuousAt (fun w : ℂ => dirichletBeta (w+u)) z := (dirichletBeta_entire (z+u)).continuousAt.comp (f := fun w : ℂ => w+(u:ℂ)) (x := z) (by fun_prop)
        filter_upwards [ht.eventually_ne hzero] with w hw using Or.inr hw
    have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ R w := by
      filter_upwards [hb,(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hpos _ hz)] with w hw hp
      exact hR w hp hw
    obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hd
    exact (DifferentiableOn.analyticOnNhd (fun w hw => (hU hw).differentiableWithinAt) ho) z hzU
  · have hn : z+(u:ℂ) ∉ S := fun h => hz ((hS _).mp h).2
    convert he z hn using 1
    dsimp [shiftedKernelIntegrand,W]
    ring

end FujiiPaper
