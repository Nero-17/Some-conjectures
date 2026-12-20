import Q494.Coord71Growth
import Q494.Coord71Fricke
import Q494.Coord71JetLimit
import Q494.ModularPrincipalGroup

namespace Q494.Modular
open Q494.Eta Filter Topology UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold

private theorem coord71_level (f : ℂ → ℂ) (hf : invariant10 f)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 10) (z : ℍ) : f (γ • z : ℍ) = f z := by
  obtain ⟨g,hg,he⟩ := principal_action γ.val (by rw [γ.property]; decide)
  have eq : mapGL ℝ γ = g := Units.ext hg.symm
  change f ((mapGL ℝ γ • z : ℍ) : ℂ) = f z
  rw [eq,he]
  change (γ.val 1 0 : ZMod 10) = 0 at hγ
  have hd := γ.property
  rw [Matrix.det_fin_two] at hd
  exact hf _ _ _ _ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ) z z.im_pos

private theorem coord71_other_limit (f : ℂ → ℂ) (hf : invariant10 f)
    (ht : ∀ W : IntMat, (W = !![0,-1;10,0] ∨ W = !![5,-3;10,-5] ∨ W = !![4,-1;10,-2]) →
      ∃ F : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → F (fracAct W z) = f z) ∧
        ∃ a : ℂ, Tendsto (fun z : ℍ => F z) atImInfty (𝓝 a))
    (γ : SL(2, ℤ)) (hγ : γ ∉ Gamma0 10) :
    IsBoundedAtImInfty (fun z : ℍ => f (γ • z : ℍ)) := by
  obtain ⟨δ,hδ,W,hw,hc⟩ := principal_matrix γ
  rcases hw with rfl | hw
  · exfalso
    rw [one_mul] at hc
    have hδγ : δ * γ ∈ Gamma0 10 := by
      change ((δ.val * γ.val) 1 0 : ZMod 10) = 0
      rw [hc, Int.cast_zero]
    exact hγ (by simpa using (Gamma0 10).mul_mem ((Gamma0 10).inv_mem hδ) hδγ)
  have hp : 0 < W.det := by
    rcases hw with rfl | rfl | rfl <;> norm_num [Matrix.det_fin_two]
  obtain ⟨F,he,a,ha⟩ := ht W hw
  obtain ⟨g,hg,eg⟩ := principal_action W hp
  have hu : Tendsto (fun z : ℍ => g • (δ • (γ • z))) atImInfty atImInfty := by
    change Tendsto (fun z : ℍ => g • (mapGL ℝ δ • (mapGL ℝ γ • z))) atImInfty atImInfty
    simp_rw [← mul_smul]
    apply principal_upper
    rw [← mul_assoc]
    change (g.val * δ.val.map (Int.castRingHom ℝ) * γ.val.map (Int.castRingHom ℝ)) 1 0 = 0
    rw [hg]
    have h := congrArg (Int.castRingHom ℝ) hc
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_add, map_mul, map_zero] using h
  have hl : Tendsto (fun z : ℍ => f (γ • z : ℍ)) atImInfty (𝓝 a) := by
    apply (ha.comp hu).congr'
    filter_upwards with z
    change F ((g • (δ • (γ • z)) : ℍ) : ℂ) = f (γ • z : ℍ)
    rw [eg, he _ (δ • (γ • z) : ℍ).im_pos, coord71_level f hf δ hδ]
  refine Asymptotics.isBigO_iff.mpr ⟨‖a‖ + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hl 1 zero_lt_one] with w hw
  simp only [Pi.one_apply, norm_one, mul_one]
  have he' := dist_triangle (f (γ • w : ℍ)) a 0
  rw [dist_zero_right,dist_zero_right] at he'
  change dist (f (γ • w : ℍ)) a < 1 at hw
  linarith

set_option maxHeartbeats 800000 in
theorem coord71_h_other {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    (fun z : ℍ => quotient ModularForm.eta hRow z) ∈ modularOther := by
  let H := quotient ModularForm.eta hRow
  have hi : invariant10 H := (modular_units h).1
  refine ⟨coord71_level H hi, ?_, coord71_other_limit H hi ?_⟩
  · intro z
    exact (eta50_quotient_diff hRow z.im_pos).mdifferentiableAt.comp z
      (UpperHalfPlane.mdifferentiable_coe z)
  obtain ⟨c,hc,ec⟩ := coord71_two_constant
  obtain ⟨hl,_,hr⟩ := coord71_limits
  have h10 (z : ℂ) (hz : 0 < z.im) : H (fracAct sunTen z) = 20 * (1 / H z) := by
    rw [← mul_div_assoc, mul_one]
    exact (eq_div_iff (eta50_units_ne hz).1).mpr
      ((mul_comm _ _).trans (coord71_fricke_mul z hz))
  have h2 (z : ℂ) (hz : 0 < z.im) :
      H (fracAct sunTwo z) = c * (1 - (H z - sunU z) * (1 / H z)) := by
    have hn : H z ≠ 0 := (eta50_units_ne hz).1
    apply mul_left_cancel₀ hn
    rw [show H z * H (fracAct sunTwo z) = c * sunU z from ec z hz]
    field_simp
    <;> ring
  have hl2 : Tendsto (fun z : ℍ => H (fracAct sunTwo z)) atImInfty (𝓝 c) := by
    have hu := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hl.mul hr)).const_mul c
    simp only [mul_zero,sub_zero,mul_one] at hu
    exact hu.congr' (Eventually.of_forall fun z => (h2 z z.im_pos).symm)
  intro W hw
  rcases hw with rfl | rfl | rfl
  · refine ⟨fun z => H (fracAct sunTen z), ?_, 0, ?_⟩
    · intro z hz
      have hp := positive_action sunTen z (by norm_num [sunTen,Matrix.det_fin_two]) hz
      change H (fracAct sunTen (fracAct sunTen z)) = H z
      rw [← fracAct_mul sunTen sunTen z hp.1]
      congr 1
      norm_num [fracAct,rowValue,sunTen,Matrix.mul_apply,Fin.sum_univ_two]
      <;> ring
    · have hu := hr.const_mul (20 : ℂ)
      rw [mul_zero] at hu
      exact hu.congr' (Eventually.of_forall fun z => (h10 z z.im_pos).symm)
  · refine ⟨fun z => H (fracAct sunTen (fracAct sunTwo z)), ?_, 20 * (1 / c), ?_⟩
    · intro z hz
      have hp := positive_action !![5,-3;10,-5] z (by norm_num [Matrix.det_fin_two]) hz
      have hp' := positive_action sunTwo _ (by norm_num [sunTwo,Matrix.det_fin_two]) hp.2
      change H (fracAct sunTen (fracAct sunTwo (fracAct !![5,-3;10,-5] z))) = H z
      rw [← fracAct_mul sunTen sunTwo _ hp'.1, ← fracAct_mul _ _ z hp.1]
      have ht := hi 1 (-1) 0 1 (by decide) (by decide) z hz
      norm_num at ht
      refine Eq.trans ?_ ht
      congr 1
      norm_num [fracAct,rowValue,sunTen,sunTwo,Matrix.mul_apply,Fin.sum_univ_two]
      <;> ring
    · have hu := ((tendsto_const_nhds (x := (1 : ℂ))).div hl2 hc).const_mul (20 : ℂ)
      exact hu.congr' (Eventually.of_forall fun z => (h10 _
        (positive_action sunTwo z (by norm_num [sunTwo,Matrix.det_fin_two]) z.im_pos).2).symm)
  · refine ⟨fun z => H (fracAct sunTwo z), ?_, c, hl2⟩
    intro z hz
    have hp := positive_action !![4,-1;10,-2] z (by norm_num [Matrix.det_fin_two]) hz
    change H (fracAct sunTwo (fracAct !![4,-1;10,-2] z)) = H z
    rw [← fracAct_mul _ _ z hp.1]
    congr 1
    norm_num [fracAct,rowValue,sunTwo,Matrix.mul_apply,Fin.sum_univ_two]
    <;> ring

end Q494.Modular
