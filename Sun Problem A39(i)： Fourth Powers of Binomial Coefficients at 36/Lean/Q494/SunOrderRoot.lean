import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Filter Topology

namespace Q494

/-- A local parameter at a zero of finite positive order. -/
theorem sun_order_root {f : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z = n) (hn : 0 < n) :
    ∃ w : ℂ → ℂ, w z = 0 ∧ deriv w z ≠ 0 ∧ AnalyticAt ℂ w z ∧
      ∀ᶠ x in 𝓝 z, f x = w x ^ n := by
  obtain ⟨g, hg, hgz, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : ∀ᶠ x in 𝓝 z, g x / g z ∈ Complex.slitPlane := by
    have hz : g z / g z ∈ Complex.slitPlane := by
      rw [div_self hgz]
      exact Complex.one_mem_slitPlane
    exact (hg.continuousAt.div_const (g z)).tendsto
      (Complex.isOpen_slitPlane.mem_nhds hz)
  let u : ℂ → ℂ := fun x =>
    Complex.exp ((Complex.log (g x / g z) + Complex.log (g z)) / (n : ℂ))
  have hu : AnalyticAt ℂ u z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp hg, hs]
      with x hx hxs
    exact ((((hx.div_const (g z)).clog hxs).add_const (Complex.log (g z))).div_const
      (n : ℂ)).cexp
  refine ⟨fun x => (x - z) * u x, by simp, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun x => (x - z) * u x) (u z) z := by
      simpa using ((hasDerivAt_id' z).sub_const z).mul hu.differentiableAt.hasDerivAt
    rw [hd.deriv]
    exact Complex.exp_ne_zero _
  · exact (analyticAt_id.sub analyticAt_const).mul hu
  · filter_upwards [hfg, hg.continuousAt.eventually_ne hgz] with x hx hxg
    change f x = ((x - z) * u x) ^ n
    rw [hx, smul_eq_mul, mul_pow]
    unfold u
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', Complex.exp_add,
      Complex.exp_log (div_ne_zero hxg hgz), Complex.exp_log hgz, div_mul_cancel₀ _ hgz]

end Q494
