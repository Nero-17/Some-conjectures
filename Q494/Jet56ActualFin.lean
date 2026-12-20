import Q494.Jet56ActualInf
import Q494.Jet50Finite
import Q494.ModularQParam

namespace Q494.Modular
open UpperHalfPlane Filter Topology Function Q494.Eta Q494.ParamGerm PowerSeries
set_option maxHeartbeats 3200000

private theorem fin_pull (τ : ℍ → ℂ) (ht : Tendsto τ atImInfty (comap Complex.im atTop))
    (a : ParamGerm.Pair ℂ)
    (ha : a ∈ ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    (fun k => a.1 (τ k), a.2) ∈ ParamGerm.ring atImInfty (fun k => Periodic.qParam 1 (τ k)) := by
  let pull : ParamGerm.Pair ℂ → ParamGerm.Pair ℍ := fun b => (fun k => b.1 (τ k), b.2)
  suffices ∀ n b, Good (comap Complex.im atTop) (Periodic.qParam 1) n b →
      Good atImInfty (fun k => Periodic.qParam 1 (τ k)) n (pull b) from
    fun n => this n a (ha n)
  intro n
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih =>
    intro b hb
    obtain ⟨h,c,hc,hg⟩ := hb
    exact ⟨h.comp ht, pull c, congrArg pull hc, ih c hg⟩

theorem jet56_actual_fin {p : ℕ} [Fact p.Prime]
    (B t u r : PowerSeries ℤ) (hu : u = t*B) (hr : u*(1+X*r) = 1)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*t)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (τ : ℍ → ℂ) (he : τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ)))
    (hq : Tendsto (fun k => Periodic.qParam p (τ k)) atImInfty (𝓝 0))
    (hn : ∀ k, Periodic.qParam p (τ k) ≠ 0) (i : ZMod p) :
    ((fun k => traceRoot p (sunH sunU) (hecke p (some i)) (τ k)),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p (Periodic.qParam 1 (1 / p)) r i.val) ∈
      ParamGerm.ring atImInfty (fun k => Periodic.qParam p (τ k)) := by
  have hτ : Tendsto τ atImInfty (comap Complex.im atTop) :=
    tendsto_coe_atImInfty.congr' he.symm
  have hH := jet56_H_div B t hΘ ht
  rw [← hu] at hH
  have eq (w : ℂ) : Periodic.qParam 1 (w / p) = Periodic.qParam p w := by
    unfold Periodic.qParam
    rw [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
    congr 1
    ring
  refine jet50_hfin heckeQ_primitive u r hr hq hn τ i ?_ ?_
  · have e : (fun k => Periodic.qParam p (τ k) ^ p) =
        (fun k => Periodic.qParam 1 (τ k)) := by
      funext k
      rw [← eq, heckeQ_pow]
    simp_rw [show ∀ k, Periodic.qParam p (τ k) ^ p = Periodic.qParam 1 (τ k) from
      fun k => congrFun e k]
    exact fin_pull τ hτ _ hH
  · have hσ : Tendsto (fun k => fracAct (hecke p (some i)) (τ k))
        atImInfty (comap Complex.im atTop) := by
      apply tendsto_comap_iff.mpr
      have e : Complex.im ∘ (fun k => fracAct (hecke p (some i)) (τ k)) =
          fun k => (1 / p : ℝ) * (τ k).im := by
        funext k
        have h : fracAct (hecke p (some i)) (τ k) =
            (τ k + i.val) / (↑(p : ℝ) : ℂ) := by simp [hecke, fracAct, rowValue]
        rw [Function.comp_apply, h, Complex.div_ofReal_im, Complex.add_im,
          Complex.natCast_im, add_zero]
        ring
      rw [e]
      have hp := (Fact.out : p.Prime).pos
      exact (tendsto_comap_iff.mp hτ).const_mul_atTop (by positivity : (0 : ℝ) < 1 / p)
    have e (k : ℍ) : Periodic.qParam 1 (1 / p) ^ i.val * Periodic.qParam p (τ k) =
        Periodic.qParam 1 (fracAct (hecke p (some i)) (τ k)) := by
      rw [heckeQ_some, eq (τ k)]
    simp_rw [e]
    exact fin_pull _ hσ _ hH

end Q494.Modular
