import Mathlib

namespace Q494

noncomputable def schwarzS (z : ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (deriv (deriv z)) w / deriv z w - 3/2*(deriv (deriv z) w / deriv z w)^2

theorem schwarzS_analytic (z : ℂ → ℂ) (hz : AnalyticAt ℂ z 0)
    (hd : deriv z 0 ≠ 0) : AnalyticAt ℂ (schwarzS z) 0 := by
  unfold schwarzS
  exact (hz.deriv.deriv.deriv.div hz.deriv hd).sub
    (analyticAt_const.mul ((hz.deriv.deriv.div hz.deriv hd).pow 2))

theorem schwarz_finite_analytic (z : ℂ → ℂ) (hz : AnalyticAt ℂ z 0)
    (hd : deriv z 0 ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    AnalyticAt ℂ (fun w => ((w^2*schwarzS z w+3/2)/4)*(-12-128*a-64*w^2)^2/(a+w^2)^2) 0 := by
  have hw : AnalyticAt ℂ (fun w : ℂ => w) 0 := analyticAt_id
  have hs := schwarzS_analytic z hz hd
  refine AnalyticAt.div ?_ ?_ (by simp [ha])
  · refine AnalyticAt.mul ?_ ?_
    · exact (((hw.pow 2).mul hs).add analyticAt_const).div analyticAt_const (by norm_num)
    · exact (analyticAt_const.sub (analyticAt_const.mul (hw.pow 2))).pow 2
  · exact (analyticAt_const.add (hw.pow 2)).pow 2

theorem schwarz_infty_analytic (z : ℂ → ℂ) (hz : AnalyticAt ℂ z 0)
    (hd : deriv z 0 ≠ 0) :
    AnalyticAt ℂ (fun w => ((w^2*schwarzS z w+15/2)/16)*(w^8-12*w^4-64)^2) 0 := by
  have hw : AnalyticAt ℂ (fun w : ℂ => w) 0 := analyticAt_id
  have hs := schwarzS_analytic z hz hd
  refine AnalyticAt.mul ?_ ?_
  · exact (((hw.pow 2).mul hs).add analyticAt_const).div analyticAt_const (by norm_num)
  · exact (((hw.pow 8).sub (analyticAt_const.mul (hw.pow 4))).sub analyticAt_const).pow 2

end Q494
