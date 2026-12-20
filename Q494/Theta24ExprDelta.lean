import Q494.Theta24Delta
import Q494.Theta24ExprBase

namespace Q494.Modular
open Function

theorem theta24Delta_expr (z : ℂ) :
    theta24Delta z = (Periodic.qParam 1 z)^18 *
      (theta24A (Periodic.qParam 1 z) * theta24B (Periodic.qParam 1 z))^12 := by
  have hp :
      (Periodic.qParam 24 z * Periodic.qParam 24 (2*z) *
        Periodic.qParam 24 (5*z) * Periodic.qParam 24 (10*z))^24 =
        (Periodic.qParam 1 z)^18 := by
    unfold Periodic.qParam
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 := Eta.eta_multiple z 1
  have h2 := Eta.eta_multiple z 2
  have h5 := Eta.eta_multiple z 5
  have h10 := Eta.eta_multiple z 10
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h2 h5 h10
  unfold theta24Delta theta24A theta24B
  rw [h1, h2, h5, h10, ← hp]
  ring

end Q494.Modular
