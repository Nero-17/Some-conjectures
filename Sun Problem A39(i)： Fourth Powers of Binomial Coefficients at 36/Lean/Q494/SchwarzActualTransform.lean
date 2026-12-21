import Q494.SchwarzActual
import Q494.SchwarzActualInvariant
import Q494.SchwarzActualChain
import Q494.SchwarzActualMobius

namespace Q494
open Filter Topology

theorem schwarz_actual_transform (X g : ℂ → ℂ) (a b c d z : ℂ)
    (hdet : a*d-b*c ≠ 0) (hden : c*z+d ≠ 0)
    (hg : ∀ᶠ t in 𝓝 z, g t = (a*t+b)/(c*t+d))
    (hx : AnalyticAt ℂ X z) (hy : AnalyticAt ℂ X (g z))
    (h : ∀ᶠ u in 𝓝 z, X (g u) = X u) : schwarzActual X (g z) = schwarzActual X z := by
  obtain ⟨ha,hp,hs⟩ := schwarz_actual_mobius g a b c d z hdet hden hg
  obtain ⟨h1,h2,h3⟩ := schwarz_actual_chain X g z hx hy ha h
  have hi := schwarz_actual_invariant _ _ _ _ _ _ _ _ _ h1 h2 h3 hp hs
  unfold schwarzActual
  rw [h.self_of_nhds]
  split_ifs
  · rfl
  · rfl
  · rw [mul_div_assoc, mul_div_assoc, hi]

end Q494
