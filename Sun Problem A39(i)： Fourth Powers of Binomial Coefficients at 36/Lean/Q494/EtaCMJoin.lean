import Q494.EtaCMPositive
import Q494.EtaCMAxis
import Q494.EtaCMRoot
import Q494.ModularCoset

namespace Q494.Eta
noncomputable section

def actualX (z : ℂ) : ℂ :=
  quotient ModularForm.eta uRow z + 6 + 25 / quotient ModularForm.eta uRow z

theorem cm_value
    (hinv : actualX (-1/(10*cmTau)) = actualX cmTau)
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y) :
    actualX cmTau = 36 ∧ 1 / actualX cmTau = 1 / 36 := by
  obtain ⟨u, hu, he⟩ := u_imaginary_positive cmTau.im cmTau_im_pos
  have ht : (cmTau.im : ℂ) * Complex.I = cmTau := by
    apply Complex.ext <;> simp [cmTau_re]
  rw [ht] at he
  apply cm_from_product actualX cmTau cmTau_fricke hinv u hu _ prod
  unfold actualX
  rw [he]

theorem cm_of_fricke_quotient
    (hfr : quotient ModularForm.eta uRow (-1/(10*cmTau)) =
      25 / quotient ModularForm.eta uRow cmTau)
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y) :
    actualX cmTau = 36 ∧ 1 / actualX cmTau = 1 / 36 := by
  apply cm_value _ prod
  unfold actualX
  rw [hfr, div_div_eq_mul_div]
  ring

end
end Q494.Eta
