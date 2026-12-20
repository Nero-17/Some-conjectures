import Q494.Jet56ActualReg
import Q494.Jet56ActualInf
import Q494.Jet56ActualFin
import Q494.CuspParamInt

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane PowerSeries
set_option maxHeartbeats 4000000

theorem jet56_actual {e : PowerSeries ℤ} (a : CuspIntData e)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (subst (X*a.B) a.F)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*a.B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (p : ℕ) [Fact p.Prime] (τ : ℍ → ℂ)
    (he : τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ))) (_hup : ∀ k, 0 < (τ k).im)
    (v : PowerSeries ℤ) (hv : v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1)
    (r : PowerSeries ℤ) (hr : (a.B * subst (X*a.B) a.F)*(1+X*r)=1)
    (_hnx : ∀ k, actualX (τ k) ≠ 0) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧
      ((fun k => sunT sunU (τ k)), traceAtPowerHom (Fact.out : p.Prime).pos (X*a.B)) ∈
        ParamGerm.ring atImInfty (fun k => Periodic.qParam p (τ k)) ∧
      ((fun k => Periodic.qParam p (τ k) ^ (p*(p-1)) *
        traceRoot p (sunH sunU) (hecke p none) (τ k)),
        traceAtPowerHom (Fact.out : p.Prime).pos ((a.B * subst (X*a.B) a.F)*v)) ∈
        ParamGerm.ring atImInfty (fun k => Periodic.qParam p (τ k)) ∧
      ∀ i : ZMod p, ((fun k => traceRoot p (sunH sunU) (hecke p (some i)) (τ k)),
        traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2 *
          (a.B * subst (X*a.B) a.F)) * regularRotation p ζ r i.val) ∈
        ParamGerm.ring atImInfty (fun k => Periodic.qParam p (τ k)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq : Tendsto (fun k => Periodic.qParam p (τ k)) atImInfty (𝓝 0) := by
    have h : Tendsto (fun k : ℍ => Periodic.qParam p (k : ℂ)) atImInfty (𝓝 0) :=
      qParam_tendsto_atImInfty (by exact_mod_cast hp : (0 : ℝ) < p)
    apply h.congr'
    filter_upwards [he] with k hk
    rw [hk]
  refine ⟨_, heckeQ_primitive (p := p), jet56_actual_reg (p := p) τ he a.B ht,
    jet56_actual_inf hp τ he _ a.B v hΘ ht hv, ?_⟩
  exact jet56_actual_fin (p := p) _ a.B _ r rfl hr hΘ ht τ he hq
    (fun _ => Complex.exp_ne_zero _)

end Q494.Modular
