import Q494.EtaInvolution

namespace Q494.Eta

open Polynomial
noncomputable section

def tNumerator : ℂ[X] := X * (X + 5) * (X + 4)
def tDenominator : ℂ[X] := ((X + 4)^2 + 4)^2

private theorem coprime_of_constant (f g a : ℂ[X]) (c : ℂ) (hc : c ≠ 0)
    (h : a * f + g = C c) : IsCoprime f g := by
  refine ⟨C c⁻¹ * a, C c⁻¹, ?_⟩
  rw [mul_assoc, ← mul_add, h, ← map_mul, inv_mul_cancel₀ hc, map_one]

theorem t_reduced : IsCoprime tNumerator tDenominator := by
  unfold tNumerator tDenominator
  apply IsCoprime.pow_right
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_left
    · apply coprime_of_constant _ _ (-(X + 8)) 20 (by norm_num)
      rw [map_ofNat]
      ring
    · apply coprime_of_constant _ _ (-(X + 3)) 5 (by norm_num)
      rw [map_ofNat]
      ring
  · apply coprime_of_constant _ _ (-(X + 4)) 4 (by norm_num)
    rw [map_ofNat]
    ring

theorem t_degrees : tNumerator.natDegree = 3 ∧ tDenominator.natDegree = 4 := by
  unfold tNumerator tDenominator
  constructor <;> compute_degree!

theorem t_degree : max tNumerator.natDegree tDenominator.natDegree = 4 := by
  rw [t_degrees.1, t_degrees.2]
  decide

theorem t_eval (h : ℂ) (z : h ≠ 0) (e : h + 5 ≠ 0) (d : h + 4 ≠ 0) :
    tNumerator.eval h / tDenominator.eval h = 1 / xOfU (uOfH h) := by
  have hu : uOfH h ≠ 0 := div_ne_zero (mul_ne_zero z e) d
  have hx : xOfU (uOfH h) = ((uOfH h)^2 + 6 * uOfH h + 25) / uOfH h := by
    unfold xOfU
    field_simp
  rw [hx, h_branch h d, div_div_eq_mul_div, div_div_eq_mul_div]
  simp [tNumerator, tDenominator, uOfH]
  congr 1
  field_simp

end
end Q494.Eta
