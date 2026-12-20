import Mathlib

namespace Q494
open Filter Topology

theorem schwarz_actual_jet_two (X w : ℂ → ℂ) (z a : ℂ)
    (hw : AnalyticAt ℂ w z) (he : ∀ᶠ u in 𝓝 z, X u = a + w u ^ 2) :
    ∀ᶠ u in 𝓝 z, deriv X u = 2 * w u * deriv w u ∧
      deriv (deriv X) u = 2 * (deriv w u)^2 + 2 * w u * deriv (deriv w) u ∧
      deriv (deriv (deriv X)) u = 6 * deriv w u * deriv (deriv w) u + 2 * w u * deriv (deriv (deriv w)) u := by
  have h1 : ∀ᶠ u in 𝓝 z, deriv X u = 2 * w u * deriv w u := by
    filter_upwards [hw.eventually_analyticAt, eventually_eventually_nhds.mpr he] with u hu h
    have h0 := hu.differentiableAt.hasDerivAt
    have e : X =ᶠ[𝓝 u] (fun u => a + w u ^ 2) := h
    refine e.deriv_eq.trans (((hasDerivAt_const u a).add (h0.pow 2)).deriv.trans ?_)
    norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring
  have h2 : ∀ᶠ u in 𝓝 z, deriv (deriv X) u = 2 * (deriv w u)^2 + 2 * w u * deriv (deriv w) u := by
    filter_upwards [hw.eventually_analyticAt, eventually_eventually_nhds.mpr h1] with u hu h
    have h0 := hu.differentiableAt.hasDerivAt
    have hD := hu.deriv.differentiableAt.hasDerivAt
    have e : deriv X =ᶠ[𝓝 u] (fun u => 2 * w u * deriv w u) := h
    refine e.deriv_eq.trans (((h0.const_mul (2 : ℂ)).mul hD).deriv.trans ?_)
    norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring
  filter_upwards [hw.eventually_analyticAt, h1, h2, eventually_eventually_nhds.mpr h2] with u hu h₁ h₂ h
  refine ⟨h₁, h₂, ?_⟩
  have h0 := hu.differentiableAt.hasDerivAt
  have hD := hu.deriv.differentiableAt.hasDerivAt
  have hDD := hu.deriv.deriv.differentiableAt.hasDerivAt
  have e : deriv (deriv X) =ᶠ[𝓝 u] (fun u => 2 * (deriv w u)^2 + 2 * w u * deriv (deriv w) u) := h
  have left := (hD.pow 2).const_mul (2 : ℂ)
  have right := (h0.const_mul (2 : ℂ)).mul hDD
  refine e.deriv_eq.trans ((left.add right).deriv.trans ?_)
  norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring

theorem schwarz_actual_jet_four (X w : ℂ → ℂ) (z : ℂ)
    (hw : AnalyticAt ℂ w z) (he : ∀ᶠ u in 𝓝 z, X u = w u ^ 4) :
    ∀ᶠ u in 𝓝 z, deriv X u = 4 * w u ^ 3 * deriv w u ∧
      deriv (deriv X) u = 12 * w u ^ 2 * (deriv w u)^2 + 4 * w u ^ 3 * deriv (deriv w) u ∧
      deriv (deriv (deriv X)) u = 24 * w u * (deriv w u)^3 + 36 * w u ^ 2 * deriv w u * deriv (deriv w) u + 4 * w u ^ 3 * deriv (deriv (deriv w)) u := by
  have h1 : ∀ᶠ u in 𝓝 z, deriv X u = 4 * w u ^ 3 * deriv w u := by
    filter_upwards [hw.eventually_analyticAt, eventually_eventually_nhds.mpr he] with u hu h
    have h0 := hu.differentiableAt.hasDerivAt
    have e : X =ᶠ[𝓝 u] (fun u => w u ^ 4) := h
    refine e.deriv_eq.trans ((h0.pow 4).deriv.trans ?_)
    norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring
  have h2 : ∀ᶠ u in 𝓝 z, deriv (deriv X) u = 12 * w u ^ 2 * (deriv w u)^2 + 4 * w u ^ 3 * deriv (deriv w) u := by
    filter_upwards [hw.eventually_analyticAt, eventually_eventually_nhds.mpr h1] with u hu h
    have h0 := hu.differentiableAt.hasDerivAt
    have hD := hu.deriv.differentiableAt.hasDerivAt
    have e : deriv X =ᶠ[𝓝 u] (fun u => 4 * w u ^ 3 * deriv w u) := h
    refine e.deriv_eq.trans ((((h0.pow 3).const_mul (4 : ℂ)).mul hD).deriv.trans ?_)
    norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring
  filter_upwards [hw.eventually_analyticAt, h1, h2, eventually_eventually_nhds.mpr h2] with u hu h₁ h₂ h
  refine ⟨h₁, h₂, ?_⟩
  have h0 := hu.differentiableAt.hasDerivAt
  have hD := hu.deriv.differentiableAt.hasDerivAt
  have hDD := hu.deriv.deriv.differentiableAt.hasDerivAt
  have e : deriv (deriv X) =ᶠ[𝓝 u] (fun u => 12 * w u ^ 2 * (deriv w u)^2 + 4 * w u ^ 3 * deriv (deriv w) u) := h
  have left := ((h0.pow 2).const_mul (12 : ℂ)).mul (hD.pow 2)
  have right := ((h0.pow 3).const_mul (4 : ℂ)).mul hDD
  refine e.deriv_eq.trans ((left.add right).deriv.trans ?_)
  norm_num [Pi.pow_apply, Pi.mul_apply] <;> ring

end Q494

