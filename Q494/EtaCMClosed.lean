import Q494.EtaActualProduct
import Q494.ModularPrincipalActual

namespace Q494.Eta

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

theorem cubic_correspondence (h : RouseWebb ModularForm.eta ord)
    (τ : ℂ) (ht : 0 < τ.im) (y : ℂ) :
    (y-actualX (3*τ))*(y-actualX (τ/3))*
      (y-actualX ((τ+1)/3))*(y-actualX ((τ+2)/3)) =
      Newton.phi (actualX τ) y :=
  actual_product _ principal_group_constant (principal_actual_mem h)
    (principal_product_mem h) τ ht y

theorem phi_triple (h : RouseWebb ModularForm.eta ord)
    (τ : ℂ) (ht : 0 < τ.im) : Newton.phi (actualX τ) (actualX (3*τ)) = 0 := by
  rw [← cubic_correspondence h τ ht, sub_self, zero_mul, zero_mul, zero_mul]

theorem cm_closed (h : RouseWebb ModularForm.eta ord) :
    actualX cmTau = 36 ∧ 1 / actualX cmTau = 1 / 36 :=
  cm_from_modular_equation (cubic_correspondence h cmTau cmTau_im_pos)

end Q494.Eta
