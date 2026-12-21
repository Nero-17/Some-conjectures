import Mathlib

namespace Q494
open Filter Topology

set_option maxHeartbeats 800000 in
theorem schwarz_actual_chain (X g : ℂ → ℂ) (z : ℂ)
    (hx : AnalyticAt ℂ X z) (hy : AnalyticAt ℂ X (g z)) (hg : AnalyticAt ℂ g z)
    (h : ∀ᶠ u in 𝓝 z, X (g u) = X u) :
    deriv X (g z) * deriv g z = deriv X z ∧
    deriv (deriv X) (g z) * (deriv g z)^2 + deriv X (g z) * deriv (deriv g) z =
      deriv (deriv X) z ∧
    deriv (deriv (deriv X)) (g z) * (deriv g z)^3 +
      3 * deriv (deriv X) (g z) * deriv g z * deriv (deriv g) z +
      deriv X (g z) * deriv (deriv (deriv g)) z = deriv (deriv (deriv X)) z := by
  have ey : ∀ᶠ u in 𝓝 z, AnalyticAt ℂ X (g u) :=
    hg.continuousAt.eventually hy.eventually_analyticAt
  have eg : ∀ᶠ u in 𝓝 z, AnalyticAt ℂ g u := hg.eventually_analyticAt
  have e1 : ∀ᶠ u in 𝓝 z, deriv X (g u) * deriv g u = deriv X u := by
    filter_upwards [ey, eg, eventually_eventually_nhds.mpr h] with u yu gu eu
    have eq : X ∘ g =ᶠ[𝓝 u] X := eu
    exact ((yu.differentiableAt.hasDerivAt.comp u
      gu.differentiableAt.hasDerivAt).deriv.symm.trans eq.deriv_eq)
  have e2 : ∀ᶠ u in 𝓝 z,
      deriv (deriv X) (g u) * (deriv g u)^2 + deriv X (g u) * deriv (deriv g) u =
        deriv (deriv X) u := by
    filter_upwards [ey, eg, eventually_eventually_nhds.mpr e1] with u yu gu eu
    have eq : ((deriv X ∘ g) * deriv g) =ᶠ[𝓝 u] deriv X := eu
    have d := (yu.deriv.differentiableAt.hasDerivAt.comp u
      gu.differentiableAt.hasDerivAt).mul gu.deriv.differentiableAt.hasDerivAt
    rw [← eq.deriv_eq, d.deriv]
    simp only [Function.comp_apply, Pi.mul_apply]
    <;> ring
  refine ⟨e1.self_of_nhds, e2.self_of_nhds, ?_⟩
  have eq : ((deriv (deriv X) ∘ g) * (deriv g)^2 +
    (deriv X ∘ g) * deriv (deriv g)) =ᶠ[𝓝 z] deriv (deriv X) := e2
  have d := ((hy.deriv.deriv.differentiableAt.hasDerivAt.comp z
    hg.differentiableAt.hasDerivAt).mul (hg.deriv.differentiableAt.hasDerivAt.pow 2)).add
    ((hy.deriv.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt).mul
      hg.deriv.deriv.differentiableAt.hasDerivAt)
  rw [← eq.deriv_eq, d.deriv]
  simp only [Function.comp_apply, Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]
  <;> ring

end Q494
