import Q494.SchwarzAnalyticCusp

namespace Q494
open Filter
open scoped Topology

set_option maxHeartbeats 1200000 in
theorem schwarz_analytic_bound {α : Type*} {l : Filter α} {q x f : α → ℂ}
    (hq : Tendsto q l (𝓝 0)) (hnz : ∀ᶠ z in l, q z ≠ 0)
    (H r : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (hr : AnalyticAt ℂ r 0) (hx : ∀ᶠ z in l, q z * x z = H (q z))
    (hf : ∀ᶠ z in l, let t := (x z)⁻¹;
                      f z = (x z)^4 * ((t * franelD t)^2 *
                        ((2/t^3 + deriv (deriv (deriv r)) t)/(1/t + deriv r t) -
                        3/2*((-1/t^2 + deriv (deriv r) t)/(1/t + deriv r t))^2))) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ ∀ᶠ z in l, q z ^ 4 * f z = J (q z) := by
  obtain ⟨ha,he⟩ := schwarz_analytic_cusp r hr
  have h0 : H 0 ≠ 0 := by rw [h1]; exact one_ne_zero
  let T : ℂ → ℂ := fun w => w/H w
  have ht : AnalyticAt ℂ T 0 :=
    analyticAt_id.div hH h0
  have hc : AnalyticAt ℂ (schwarzAnalyticCusp r) (T 0) := by
    simpa [T] using ha
  refine ⟨fun w => H w ^ 4 * schwarzAnalyticCusp r (w/H w),
    (hH.pow 4).mul (hc.comp ht), ?_⟩
  have hn : ∀ᶠ z in l, H (q z) ≠ 0 :=
    hq.eventually (hH.continuousAt.eventually_ne h0)
  have htend : Tendsto (fun z => q z/H (q z)) l (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [T, Function.comp_def, zero_div] using ht.continuousAt.tendsto.comp hq
    · filter_upwards [hnz, hn] with z hz hh
      exact div_ne_zero hz hh
  filter_upwards [hx, hf, hnz, htend.eventually he] with z hh hval hz hlocal
  have hcoord : q z / H (q z) = (x z)⁻¹ := by
    rw [← hh, div_mul_eq_div_div, div_self hz, one_div]
  dsimp only at hval hlocal ⊢
  rw [hlocal, hcoord, hval, ← hh, mul_pow]
  ring

end Q494
