import Q494.Elliptic71Residue

namespace Q494

theorem elliptic71_orbit (a b c x y : ℤ) (hc : 0 < c)
    (hd : -a^2-b*c = 1) (hl : 10 ∣ c)
    (hxy : c*x^2-2*a*x*y-b*y^2 = 1) :
    ∃ r p q s t : ℤ, (r = 3 ∨ r = -3) ∧ p*t-q*s = 1 ∧ 10 ∣ s ∧
      (p : ℂ) * ((r + Complex.I) / 10) + q =
      ((a + Complex.I) / (c : ℂ)) * (s * ((r + Complex.I) / 10) + t) := by
  let u := a*x+b*y
  let v := c*x-a*y
  have hdet : x*v-u*y = 1 := by unfold u v; linear_combination hxy
  have hnorm : y^2+v^2 = c := by
    unfold v
    linear_combination c*hxy - y^2*hd
  obtain ⟨r, hr, hs⟩ : ∃ r : ℤ, (r = 3 ∨ r = -3) ∧ 10 ∣ y-r*v := by
    rcases elliptic71_residue y v (hnorm.symm ▸ hl : 10 ∣ y^2+v^2) with h | h
    · exact ⟨3, Or.inl rfl, h⟩
    · exact ⟨-3, Or.inr rfl, by simpa [neg_mul] using h⟩
  refine ⟨r, x-r*u, u, y-r*v, v, hr, ?_, hs, ?_⟩
  · linear_combination hdet
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : -(a : ℂ)^2-(b : ℂ)*c = 1 := by exact_mod_cast hd
  have he : (x : ℂ)*Complex.I+u =
      ((a + Complex.I) / (c : ℂ)) * (y*Complex.I+v) := by
    unfold u v
    push_cast
    field_simp
    <;> linear_combination -(y : ℂ)*hd' - (y : ℂ)*Complex.I_sq
  push_cast
  rcases hr with rfl | rfl <;> push_cast <;>
    first
    | linear_combination ((1-3*Complex.I)*he + 3*((x : ℂ) -
        ((a + Complex.I) / (c : ℂ))*y)*Complex.I_sq) / 10
    | linear_combination ((1+3*Complex.I)*he - 3*((x : ℂ) -
        ((a + Complex.I) / (c : ℂ))*y)*Complex.I_sq) / 10

end Q494
