import Mathlib

namespace Q494
open Filter Topology

noncomputable def schwarzShift (H : ℂ → ℂ) (q : ℂ) := q * deriv H q - H q

theorem schwarzShift_analytic {H : ℂ → ℂ} {w : ℂ} (h : AnalyticAt ℂ H w) :
    AnalyticAt ℂ (schwarzShift H) w := by
  have hi : AnalyticAt ℂ (fun t : ℂ => t) w := analyticAt_id
  exact (hi.mul h.deriv).sub h

private theorem schwarz_q_step (q F H : ℂ → ℂ) (z c a : ℂ) (hq : q z ≠ 0)
    (hd : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ q u ∧ deriv q u = c * q u)
    (ha : AnalyticAt ℂ H (q z)) (hf : ∀ᶠ u in 𝓝 z, q u * F u = a * H (q u)) :
    ∀ᶠ u in 𝓝 z, q u * deriv F u = (a*c) * schwarzShift H (q u) := by
  have hc := hd.self_of_nhds.1.continuousAt
  filter_upwards [hd, hc.eventually_ne hq, hc.eventually ha.eventually_analyticAt,
    eventually_eventually_nhds.mpr hf] with u du nu au fu
  have eq : F =ᶠ[𝓝 u] ((fun _ : ℂ => a) * (H ∘ q)) / q := by
    filter_upwards [fu, du.1.continuousAt.eventually_ne nu] with v fv nv
    change F v = a * H (q v) / q v
    exact (eq_div_iff nv).mpr ((mul_comm _ _).trans fv)
  have dq := du.1.hasDerivAt
  have d := ((hasDerivAt_const u a).mul
    (au.differentiableAt.hasDerivAt.comp u dq)).div dq nu
  rw [eq.deriv_eq, d.deriv, schwarzShift]
  simp only [Pi.mul_apply, Function.comp_apply, du.2]
  field_simp [nu]
  <;> ring

theorem schwarz_q_jet (q F H : ℂ → ℂ) (z c : ℂ) (hq : q z ≠ 0)
    (hd : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ q u ∧ deriv q u = c * q u)
    (ha : AnalyticAt ℂ H (q z)) (hf : ∀ᶠ u in 𝓝 z, q u * F u = H (q u)) :
    q z * deriv F z = c * schwarzShift H (q z) ∧
    q z * deriv (deriv F) z = c^2 * schwarzShift (schwarzShift H) (q z) ∧
    q z * deriv (deriv (deriv F)) z =
      c^3 * schwarzShift (schwarzShift (schwarzShift H)) (q z) := by
  have e1 := schwarz_q_step q F H z c 1 hq hd ha (by simpa only [one_mul] using hf)
  simp only [one_mul] at e1
  have e2 := schwarz_q_step q (deriv F) (schwarzShift H) z c c hq hd
    (schwarzShift_analytic ha) e1
  have e3 := schwarz_q_step q (deriv (deriv F)) (schwarzShift (schwarzShift H))
    z c (c*c) hq hd (schwarzShift_analytic (schwarzShift_analytic ha)) e2
  refine ⟨e1.self_of_nhds, ?_, ?_⟩
  · rw [pow_two]
    exact e2.self_of_nhds
  · rw [pow_succ, pow_two]
    exact e3.self_of_nhds

end Q494
