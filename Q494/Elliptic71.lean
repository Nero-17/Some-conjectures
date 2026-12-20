import Q494.ModularCoset

namespace Q494.Modular

theorem elliptic71_trace (a b c d : ℤ) (det : a*d-b*c = 1)
    (level : 10 ∣ c) (ell : (a+d)^2 < 4) : a+d = 0 := by
  obtain ⟨k, rfl⟩ := level
  have ha : ¬ 2 ∣ a := by
    rintro ⟨j, rfl⟩
    have : 2 * (j*d-5*b*k) = 1 := by linear_combination det
    omega
  have hd : ¬ 2 ∣ d := by
    rintro ⟨j, rfl⟩
    have : 2 * (a*j-5*b*k) = 1 := by linear_combination det
    omega
  have lo : -2 < a+d := by nlinarith
  have hi : a+d < 2 := by nlinarith
  omega

theorem elliptic71_square (a b c d : ℤ) (det : a*d-b*c = 1)
    (level : 10 ∣ c) (ell : (a+d)^2 < 4) :
    a*a+b*c = -1 ∧ a*b+b*d = 0 ∧ c*a+d*c = 0 ∧ c*b+d*d = -1 := by
  have h := elliptic71_trace a b c d det level ell
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a*h - det
  · linear_combination b*h
  · linear_combination c*h
  · linear_combination d*h - det

theorem elliptic71_count (e₂ e₃ : ℕ)
    (genus : (0 : ℤ) = 12 + 18 - 6*4 - 3*(e₂ : ℤ) - 4*(e₃ : ℤ)) :
    e₂ = 2 ∧ e₃ = 0 := by omega

variable {K : Type*} [Field K] [CharZero K]

theorem elliptic71_fixed_values (i h : K) (hi : i^2 = -1)
    (hf : wTwo h = h) : h = -4 + 2*i ∨ h = -4 + 2*(-i) := by
  have hn : h + 4 ≠ 0 := by
    intro he
    unfold wTwo at hf
    rw [he, div_zero] at hf
    rw [← hf] at he
    norm_num at he
  have he := (div_eq_iff hn).mp (show -4*(h+5)/(h+4) = h from hf)
  have hp : (h - (-4 + 2*i)) * (h - (-4 + 2*(-i))) = 0 := by
    linear_combination -he - 4*hi
  simpa only [sub_eq_zero] using mul_eq_zero.mp hp

theorem elliptic71_pair (i h k : K) (hi : i^2 = -1)
    (hf : wTwo h = h) (kf : wTwo k = k) (hne : h ≠ k) :
    (h = -4 + 2*i ∧ k = -4 + 2*(-i)) ∨
    (h = -4 + 2*(-i) ∧ k = -4 + 2*i) := by
  rcases elliptic71_fixed_values i h hi hf with rfl | rfl <;>
    rcases elliptic71_fixed_values i k hi kf with rfl | rfl
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne rfl).elim

end Q494.Modular
