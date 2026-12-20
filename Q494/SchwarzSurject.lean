import Q494.ModularConstantAlgebra

open UpperHalfPlane Filter
open scoped Manifold MatrixGroups

namespace Q494

theorem schwarz_surject (G : Subgroup (GL (Fin 2) ℝ)) (x : modularPlus G)
    (hc : ∀ g ∈ modularPlus G, Asymptotics.IsBigO atImInfty g (fun _ => (1 : ℂ)) →
      ∀ z w, g z = g w)
    (hx : Tendsto (fun z => ‖x.val z‖) atImInfty atTop) :
    ∀ a : ℂ, ∃ z : ℍ, x.val z = a := by
  intro a
  by_contra h
  have hn (z : ℍ) : x.val z - a ≠ 0 := sub_ne_zero.mpr (fun e => h ⟨z, e⟩)
  let g : ℍ → ℂ := fun z => (x.val z - a)⁻¹
  have hg : g ∈ modularPlus G := by
    refine ⟨fun γ hγ z => ?_, fun z => ?_⟩
    · simp only [g, x.property.1 γ hγ z]
    · have hd : DifferentiableAt ℂ (fun y : ℂ => (y - a)⁻¹) (x.val z) :=
        (differentiableAt_id.sub_const a).inv (hn z)
      exact hd.mdifferentiableAt.comp z (x.property.2 z)
  have hb : Asymptotics.IsBigO atImInfty g (fun _ => (1 : ℂ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hx.eventually (eventually_ge_atTop (‖a‖ + 1))] with z hz
    change ‖(x.val z - a)⁻¹‖ ≤ 1 * ‖(1 : ℂ)‖
    rw [norm_inv, norm_one, one_mul]
    apply inv_le_one_of_one_le₀
    have ht := norm_sub_norm_le (x.val z) a
    change ‖a‖ + 1 ≤ ‖x.val z‖ at hz
    linarith
  obtain ⟨z, _⟩ := (hx.eventually (eventually_gt_atTop 0)).exists
  obtain ⟨w, hw⟩ := (hx.eventually (eventually_gt_atTop ‖x.val z‖)).exists
  have heq : (x.val w - a)⁻¹ = (x.val z - a)⁻¹ := hc g hg hb w z
  have he : x.val w = x.val z := sub_left_inj.mp (inv_injective heq)
  exact (ne_of_gt hw) (congrArg norm he)

end Q494
