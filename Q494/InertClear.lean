import Q494.InertSym
import Q494.ModularPrincipalHolo
namespace Q494.Modular
open Polynomial
noncomputable section
def inertClear (k : ℕ) (N D : ℂ → ℂ) (d : ℕ) (z : ℂ) : ℂ := inertSym k N d z * Eta.actualX z ^ (k*d) * D z ^ (k*(32-d))
theorem inertClear_diff (k : ℕ) (N D : ℂ → ℂ) (d : ℕ) (z : ℂ) (hz : 0 < z.im) (h : ∀ i, DifferentiableAt ℂ (slashEven k N (hecke 31 i)) z) (hD : DifferentiableAt ℂ D z) : DifferentiableAt ℂ (inertClear k N D d) z := ((inertSym_diff k N d z h).mul ((actualX_differentiableAt hz).pow (k*d))).mul (hD.pow (k*(32-d)))
theorem inertClear_coeff (k : ℕ) (N D : ℂ → ℂ) (d : ℕ) (z a : ℂ) (ha : a ≠ 0) (hd : d ≤ 32) (hD : D z = Eta.actualX z / a) : inertClear k N D d z = (∏ i, (C ((31 : ℂ)^k)*X - C ((31 : ℂ)^k*(slashEven k N (hecke 31 i) z / a^k)))).coeff d * Eta.actualX z ^ (k*32) := by
  have he : k*32 = k*d + k*(32-d) := by rw [← Nat.mul_add, Nat.add_sub_of_le hd]
  rw [inertClear, hD, div_pow, inertSym_coeff k N d z a ha, he, pow_add]
  ring
end
end Q494.Modular
