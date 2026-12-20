import Mathlib

namespace Q494
open Filter Topology

theorem schwarz_inverse (w : ℂ → ℂ) (z0 : ℂ) (hw : AnalyticAt ℂ w z0)
    (h0 : w z0 = 0) (hd : deriv w z0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ deriv g 0 ≠ 0 ∧ g 0 = z0 ∧
      ∀ᶠ y in 𝓝 (0 : ℂ), w (g y) = y := by
  let g := hw.hasStrictDerivAt.localInverse w (deriv w z0) z0 hd
  have ha : AnalyticAt ℂ g (w z0) := hw.analyticAt_localInverse hd
  have hg : deriv g (w z0) = (deriv w z0)⁻¹ :=
    (hw.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv
  have hl : g (w z0) = z0 := (hw.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hr : ∀ᶠ y in 𝓝 (w z0), w (g y) = y := hw.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at ha hg hl hr
  exact ⟨g, ha, hg.symm ▸ inv_ne_zero hd, hl, hr⟩

end Q494
