import Q494.Invariant

namespace Q494
open Filter Topology

noncomputable def schwarzAnalyticCusp (r : ℂ → ℂ) (t : ℂ) : ℂ :=
  (franelD t)^2 * ((2 + t^3 * deriv (deriv (deriv r)) t) * (1 + t * deriv r t) -
    3/2 * (-1 + t^2 * deriv (deriv r) t)^2) / (1 + t * deriv r t)^2

private theorem cusp_clear_complex (t a b c : ℂ) (ht : t ≠ 0) (ha : 1 + t*a ≠ 0) :
    (franelD t)^2 * ((2 + t^3*c)*(1 + t*a) - 3/2*(-1 + t^2*b)^2) / (1 + t*a)^2 =
      (t * franelD t)^2 * ((2/t^3+c)/(1/t+a) - 3/2*((-1/t^2+b)/(1/t+a))^2) := by
  have h : 1/t+a = (1+t*a)/t := by field_simp
  rw [h]
  field_simp [ht, ha]
  <;> ring

theorem schwarz_analytic_cusp (r : ℂ → ℂ) (hr : AnalyticAt ℂ r 0) :
    AnalyticAt ℂ (schwarzAnalyticCusp r) 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), schwarzAnalyticCusp r t =
      (t * franelD t)^2 * ((2/t^3 + deriv (deriv (deriv r)) t)/(1/t + deriv r t) -
        3/2*((-1/t^2 + deriv (deriv r) t)/(1/t + deriv r t))^2) := by
  have hi : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have hh : AnalyticAt ℂ (fun t : ℂ => 1 + t * deriv r t) 0 :=
    analyticAt_const.add (hi.mul hr.deriv)
  have hd : AnalyticAt ℂ franelD (0 : ℂ) := by
    unfold franelD
    exact (analyticAt_const.sub (analyticAt_const.mul hi)).sub
      (analyticAt_const.mul (hi.pow 2))
  have hk : AnalyticAt ℂ (fun t : ℂ => 2 + t^3 * deriv (deriv (deriv r)) t) 0 :=
    analyticAt_const.add ((hi.pow 3).mul hr.deriv.deriv.deriv)
  have hj : AnalyticAt ℂ (fun t : ℂ => -1 + t^2 * deriv (deriv r) t) 0 :=
    analyticAt_const.add ((hi.pow 2).mul hr.deriv.deriv)
  constructor
  · exact ((hd.pow 2).mul ((hk.mul hh).sub (analyticAt_const.mul (hj.pow 2)))).div
      (hh.pow 2) (by simp)
  · have hn : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * deriv r t ≠ 0 :=
      hh.continuousAt.eventually_ne (by simp)
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with t ht ha
    exact cusp_clear_complex t _ _ _ ht ha

end Q494
