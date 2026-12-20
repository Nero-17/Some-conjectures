import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

namespace Q494

theorem sun_order_deriv {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hz : f z = 0) (hf : analyticOrderAt f z ≠ ⊤) :
    analyticOrderAt f z = analyticOrderAt (deriv f) z + 1 := by
  clear hf
  simpa [hz] using ha.analyticOrderAt_deriv_add_one.symm

end Q494
