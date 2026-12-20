import Q494.Coord71Trace
import Q494.Elliptic71Eta

namespace Q494.Modular
open scoped ComplexConjugate
open Q494.Eta Q494.Elliptic71Fixed

theorem elliptic71_conj (z : ℂ) : coord71H (-conj z) = conj (coord71H z) := by
  unfold coord71H quotient
  have he (n : ℕ) : ModularForm.eta (n * -conj z) = conj (ModularForm.eta (n*z)) := by
    rw [← elliptic71_eta]
    simp
  have h₂ := he 2
  have h₅ := he 5
  have h₁₀ := he 10
  push_cast at h₂ h₅ h₁₀
  rw [elliptic71_eta, h₂, h₅, h₁₀]
  simp only [map_mul, map_zpow₀]

theorem elliptic71_actual_values
    (act : ∀ z : ℂ, 0 < z.im → coord71H (fracAct sunTwo z) = wTwo (coord71H z)) :
    ∃ i : ℂ, i^2 = -1 ∧ coord71H (representative 3) = -4 + 2*i ∧
      coord71H (representative (-3)) = -4 + 2*(-i) := by
  have hp := (elliptic 3 (Or.inl rfl)).1
  have hf : fracAct sunTwo (representative 3) = representative 3 := by
    have hn := (positive_action sunTwo (representative 3)
      (by norm_num [sunTwo, Matrix.det_fin_two]) hp).1
    apply (div_eq_iff hn).2
    norm_num [rowValue, sunTwo, representative]
    <;> linear_combination -Complex.I_sq / 10
  have he := act _ hp
  rw [hf] at he
  have hm : representative (-3) = -conj (representative 3) := by
    simp [representative, map_ofNat]
    <;> ring
  rw [hm, elliptic71_conj]
  rcases elliptic71_fixed_values Complex.I _ Complex.I_sq he.symm with h | h
  · exact ⟨Complex.I, Complex.I_sq, h, by rw [h]; simp [map_ofNat]⟩
  · exact ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], h, by rw [h]; simp [map_ofNat]⟩

end Q494.Modular

