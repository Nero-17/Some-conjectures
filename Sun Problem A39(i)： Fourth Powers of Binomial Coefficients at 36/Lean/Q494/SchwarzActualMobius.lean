import Mathlib

namespace Q494
open Filter Topology

theorem schwarz_actual_mobius (g : ℂ → ℂ) (a b c d z : ℂ)
    (hdet : a*d-b*c ≠ 0) (hden : c*z+d ≠ 0)
    (hg : ∀ᶠ t in 𝓝 z, g t = (a*t+b)/(c*t+d)) :
    AnalyticAt ℂ g z ∧ deriv g z ≠ 0 ∧
      2*deriv g z*deriv (deriv (deriv g)) z = 3*(deriv (deriv g) z)^2 := by
  have aff (x y u : ℂ) : HasDerivAt (fun t : ℂ => x*t+y) x u := by
    simpa using ((hasDerivAt_id' u).const_mul x).add_const y
  have an (x y : ℂ) : AnalyticAt ℂ (fun t : ℂ => x*t+y) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have eg : g =ᶠ[𝓝 z] (fun t => (a*t+b)/(c*t+d)) := hg
  refine ⟨((an a b).div (an c d) hden).congr eg.symm, ?_⟩
  have hn : ∀ᶠ t in 𝓝 z, c*t+d ≠ 0 :=
    (an c d).continuousAt.eventually_ne hden
  have h1 : deriv g =ᶠ[𝓝 z] (fun t => (a*d-b*c)/(c*t+d)^2) := by
    filter_upwards [hn, eventually_eventually_nhds.mpr hg] with u hu he
    have e : g =ᶠ[𝓝 u] (fun t => (a*t+b)/(c*t+d)) := he
    refine e.deriv_eq.trans (((aff a b u).div (aff c d u) hu).deriv.trans ?_)
    ring
  have h2 : deriv (deriv g) =ᶠ[𝓝 z] (fun t => (-2*c*(a*d-b*c))/(c*t+d)^3) := by
    filter_upwards [hn, eventually_eventually_nhds.mpr h1] with u hu he
    have e : deriv g =ᶠ[𝓝 u] (fun t => (a*d-b*c)/(c*t+d)^2) := he
    refine e.deriv_eq.trans (((hasDerivAt_const u (a*d-b*c)).div
      ((aff c d u).pow 2) (pow_ne_zero 2 hu)).deriv.trans ?_)
    norm_num <;> field_simp <;> ring
  refine ⟨h1.eq_of_nhds.symm ▸ div_ne_zero hdet (pow_ne_zero 2 hden), ?_⟩
  have h3 := h2.deriv_eq.trans ((hasDerivAt_const z (-2*c*(a*d-b*c))).div
    ((aff c d z).pow 3) (pow_ne_zero 3 hden)).deriv
  rw [h3, h1.eq_of_nhds, h2.eq_of_nhds]
  norm_num <;> field_simp <;> ring

end Q494
