import Q494.Jet50Regular
import Q494.Split50Path

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane

theorem jet56_actual_reg {p : ℕ} [Fact p.Prime] (τ : ℍ → ℂ)
    (he : τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ))) (t : PowerSeries ℤ)
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    ((fun k => sunT sunU (τ k)), traceAtPowerHom (Fact.out : p.Prime).pos
      (PowerSeries.X*t)) ∈ ParamGerm.ring atImInfty (fun k => Periodic.qParam p (τ k)) := by
  have hp := (Fact.out : p.Prime).pos
  have hτ : Tendsto τ atImInfty (comap Complex.im atTop) := by
    apply Tendsto.congr' he.symm
    rw [tendsto_comap_iff]
    exact tendsto_comap
  have hq : Tendsto (fun k => Periodic.qParam p (τ k)) atImInfty (𝓝 0) := by
    have h : Tendsto (fun k : ℍ => Periodic.qParam p (k : ℂ)) atImInfty (𝓝 0) :=
      qParam_tendsto_atImInfty (by exact_mod_cast hp : (0 : ℝ) < p)
    apply h.congr'
    filter_upwards [he] with k hk
    rw [hk]
  have hb (k : ℍ) : Periodic.qParam 1 (τ k) = Periodic.qParam p (τ k) ^ p := by
    unfold Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  rw [traceAtPowerHom, RingHom.comp_apply, cuspSubst_apply]
  exact ParamGerm.compose_power hq τ hτ p hp hb
    (⟨_, ht⟩ : ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))

end Q494.Modular
