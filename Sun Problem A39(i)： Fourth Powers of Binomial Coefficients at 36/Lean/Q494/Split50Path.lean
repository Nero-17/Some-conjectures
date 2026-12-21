import Q494.SunOnto
import Q494.EtaCMClosed

namespace Q494.Modular
open UpperHalfPlane Filter Function Q494.Eta
open scoped Topology

theorem split50_path {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (hrw : Eta.RouseWebb ModularForm.eta ord) {p : ℕ} (hp : 0 < p) :
    ∃ τ : ℍ → ℂ, (∀ k, 0 < (τ k).im) ∧ (∀ k, actualX (τ k) ≠ 0) ∧
      (∃ j, τ j = cmRadical/10) ∧
      Tendsto (fun k => Periodic.qParam p (τ k)) atImInfty (𝓝 0) ∧
      (∀ k, Periodic.qParam p (τ k) ≠ 0) ∧
      τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ)) := by
  classical
  let τ : ℍ → ℂ := fun k => if actualX (k : ℂ) = 0 then cmTau else (k : ℂ)
  have hc : actualX cmTau ≠ 0 := by rw [(cm_closed hrw).1]; norm_num
  have he : τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ)) := by
    filter_upwards [sun_norm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact if_neg (norm_pos_iff.mp hk)
  refine ⟨τ, ?_, ?_, ⟨⟨cmTau, cmTau_im_pos⟩, ?_⟩, ?_, fun _ => Complex.exp_ne_zero _, he⟩
  · intro k
    dsimp [τ]
    split
    · exact cmTau_im_pos
    · exact k.im_pos
  · intro k
    dsimp [τ]
    split
    · exact hc
    · assumption
  · change (if actualX cmTau = 0 then cmTau else cmTau) = cmTau
    simp
  · have hq : Tendsto (fun k : ℍ => Periodic.qParam p (k : ℂ)) atImInfty (𝓝 0) :=
      qParam_tendsto_atImInfty (by exact_mod_cast hp : (0 : ℝ) < p)
    apply hq.congr'
    filter_upwards [he] with k hk
    rw [hk]

end Q494.Modular
