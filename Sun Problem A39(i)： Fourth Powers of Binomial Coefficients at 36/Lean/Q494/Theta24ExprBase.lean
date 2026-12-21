import Q494.SunEta
import Q494.EtaQExpansion
import Q494.EtaEulerHolomorphic

noncomputable section
namespace Q494.Modular
open Function

def theta24A (q : ℂ) := (Eta.etaEuler q 1 * Eta.etaEuler q 2)^2
def theta24B (q : ℂ) := (Eta.etaEuler q 5 * Eta.etaEuler q 10)^2

theorem theta24U_expr (z : ℂ) :
    sunU z = theta24A (Periodic.qParam 1 z) /
      (Periodic.qParam 1 z * theta24B (Periodic.qParam 1 z)) := by
  unfold sunU theta24A theta24B
  rw [Eta.eta_u_product, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end Q494.Modular
