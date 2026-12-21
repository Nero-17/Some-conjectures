import BetaGoodHeights
import Mathlib.Analysis.Complex.Schwarz

open Set Filter
open scoped Topology
namespace FujiiPaper
noncomputable section

/-- Simultaneously remove the principal parts at any finite collection of
beta zeros. The same function extends the remainder across every chosen point. -/
theorem beta_regular_part (S : Finset ℂ) :
    ∃ R : ℂ → ℂ, (∀ z, z ∈ S ∨ dirichletBeta z ≠ 0 → AnalyticAt ℂ R z) ∧
      ∀ z ∉ S, deriv dirichletBeta z / dirichletBeta z =
        (∑ a ∈ S, (betaMultiplicity a : ℂ)/(z-a)) + R z := by
  classical
  choose h ha he using beta_log_derivative_principal_part
  let P := fun (a z : ℂ) => (betaMultiplicity a : ℂ)/(z-a)
  let R := fun z : ℂ => if z ∈ S then h z z - ∑ a ∈ S.erase z, P a z
    else deriv dirichletBeta z / dirichletBeta z - ∑ a ∈ S, P a z
  have hsum (F : Finset ℂ) (z : ℂ) (hz : z ∉ F) :
      AnalyticAt ℂ (fun w => ∑ a ∈ F, P a w) z := by
    simp_rw [← Finset.sum_apply]
    apply Finset.analyticAt_sum
    intro a haf
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (fun heq => hz (heq ▸ haf)))
  refine ⟨R, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hmem : z ∈ S
    · have hu : ∀ᶠ w in 𝓝 z, w ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase z S)
      apply ((ha z).sub (hsum _ z (Finset.notMem_erase z S))).congr
      have hp := eventually_nhdsWithin_iff.mp (he z)
      filter_upwards [hu,hp] with w hw hloc
      by_cases hwz : w = z
      · subst w
        simp [R, hmem, Pi.sub_apply]
      · have hnot : w ∉ S := fun hs => hw (Finset.mem_erase.mpr ⟨hwz,hs⟩)
        have hl := hloc (show w ∈ ({z}ᶜ : Set ℂ) from hwz)
        have hs := Finset.sum_erase_add S (fun a => P a w) hmem
        simp only [R, if_neg hnot, Pi.sub_apply]
        change h z w - _ = deriv dirichletBeta w / dirichletBeta w - _
        rw [hl, ← hs]
        dsimp [P]
        ring
    · have hn := hz.resolve_left hmem
      apply (((dirichletBeta_entire z).deriv.div (dirichletBeta_entire z) hn).sub (hsum S z hmem)).congr
      filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hmem] with w hw
      simp [R, show w ∉ S from hw]
  · simp [R, hz, P]

theorem beta_disk_regular_part (c : ℂ) (r : ℝ) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ Metric.closedBall c r ∧ dirichletBeta z = 0) ∧
      ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (Metric.closedBall c r) ∧
        ∀ z ∈ Metric.closedBall c r, dirichletBeta z ≠ 0 →
          deriv dirichletBeta z / dirichletBeta z =
            (∑ a ∈ S, (betaMultiplicity a : ℂ)/(z-a)) + R z := by
  classical
  let hf := beta_zeros_finite_on_compact (isCompact_closedBall c r)
  obtain ⟨R,hr,he⟩ := beta_regular_part hf.toFinset
  refine ⟨hf.toFinset, fun _ => hf.mem_toFinset, R, fun z hz => hr z ?_, fun z _ hn => he z ?_⟩
  · by_cases h : dirichletBeta z = 0
    · exact Or.inl (hf.mem_toFinset.mpr ⟨hz,h⟩)
    · exact Or.inr h
  · exact fun h => hn (hf.mem_toFinset.mp h).2

/-- Real-part version of Schwarz's derivative bound for an analytic logarithm
on a disk. Only an upper bound on the real part is needed. -/
theorem disk_real_part_deriv_bound {F : ℂ → ℂ} {c : ℂ} {r A : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ F (Metric.ball c r))
    (hb : ∀ z ∈ Metric.ball c r, (F z).re < A) :
    ‖deriv F c‖ ≤ 2*(A-(F c).re)/r := by
  let B : ℝ := A-(F c).re
  have hB : 0 < B := sub_pos.mpr (hb c (Metric.mem_ball_self hr))
  let u := fun z => F z - F c
  let g := fun z => u z / ((2*B:ℝ)-u z)
  have hu : DifferentiableOn ℂ u (Metric.ball c r) := hf.sub_const _
  have hsq (z : ℂ) (hz : z ∈ Metric.ball c r) : ‖u z‖ < ‖((2*B:ℝ):ℂ)-u z‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    have hu' : (u z).re < B := by
      change (F z).re - (F c).re < A - (F c).re
      linarith [hb z hz]
    nlinarith only [mul_pos hB (sub_pos.mpr hu')]
  have hne (z : ℂ) (hz : z ∈ Metric.ball c r) : ((2*B:ℝ):ℂ)-u z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hsq z hz))
  have hg : DifferentiableOn ℂ g (Metric.ball c r) :=
    hu.div ((differentiableOn_const _).sub hu) hne
  have hgc : g c = 0 := by simp [g,u]
  have hm : MapsTo g (Metric.ball c r) (Metric.ball (g c) 1) := by
    rw [hgc]
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    change ‖u z / _‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hne z hz))]
    exact hsq z hz
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball hg (hm.mono_right Metric.ball_subset_closedBall) hr
  have hu' := (hf.differentiableAt (Metric.ball_mem_nhds c hr)).hasDerivAt.sub_const (F c)
  have hv := hu'.div ((hasDerivAt_const c ((2*B:ℝ):ℂ)).sub hu') (hne c (Metric.mem_ball_self hr))
  have hd : deriv g c = deriv F c / ((2*B:ℝ):ℂ) := by
    have he := hv.deriv
    change deriv g c = _ at he
    rw [he]
    simp only [Pi.sub_apply, sub_self, sub_zero, zero_mul, mul_zero]
    have hn : ((2*B:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    generalize ((2*B:ℝ):ℂ) = v at hn ⊢
    field_simp <;> ring
  rw [hd, norm_div, Complex.norm_of_nonneg (by positivity : 0 ≤ 2*B),
    div_le_iff₀ (by positivity)] at h
  change ‖deriv F c‖ ≤ 2*B/r
  linarith only [show 1/r*(2*B) = 2*B/r by ring, h]

end
end FujiiPaper
