import Q494.T1Represent
import Q494.T2Jacobi

namespace Q494

private theorem symbol_of_square_class {p m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hlt : m < p) (a x : ℤ)
    (h : (p : ℤ) % m = (a*x^2) % (m : ℤ)) :
    jacobiSym (p : ℤ) m = jacobiSym a m := by
  have hn : jacobiSym (p : ℤ) m ≠ 0 := by
    apply jacobiSym.ne_zero
    rw [Int.gcd_natCast_natCast]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt)
  have he := jacobiSym.mod_left' (b := m) h
  rw [jacobiSym.mul_left, jacobiSym.pow_left] at he
  rcases jacobiSym.trichotomy x m with hx | hx | hx <;>
    simp [hx] at he <;> first | exact he | exact (hn he).elim

theorem four_forms_with_signs {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (hj : jacobiSym (-30) p = 1) :
    ∃ x y : ℤ,
      ((p : ℤ) = x^2 + 30*y^2 ∧ jacobiSym 2 p = 1 ∧
       jacobiSym (p : ℤ) 3 = 1 ∧ jacobiSym (p : ℤ) 5 = 1) ∨
      ((p : ℤ) = 2*x^2 + 15*y^2 ∧ jacobiSym 2 p = 1 ∧
       jacobiSym (p : ℤ) 3 = -1 ∧ jacobiSym (p : ℤ) 5 = -1) ∨
      ((p : ℤ) = 3*x^2 + 10*y^2 ∧ jacobiSym 2 p = -1 ∧
       jacobiSym (p : ℤ) 3 = 1 ∧ jacobiSym (p : ℤ) 5 = -1) ∨
      ((p : ℤ) = 5*x^2 + 6*y^2 ∧ jacobiSym 2 p = -1 ∧
       jacobiSym (p : ℤ) 3 = -1 ∧ jacobiSym (p : ℤ) 5 = 1) := by
  have ht := t2_jacobi_neg_thirty_two hp h
  rw [hj, one_mul, show (15 : ℕ) = 3*5 by decide, jacobiSym.mul_right] at ht
  obtain ⟨x, y, hr⟩ := four_forms_of_jacobi hp hj
  refine ⟨x, y, ?_⟩
  rcases hr with hr | hr | hr | hr
  · have h3 := symbol_of_square_class (m := 3) hp (by decide) (by omega) 1 x
      (by rw [hr]; norm_num <;> omega)
    have h5 := symbol_of_square_class (m := 5) hp (by decide) (by omega) 1 x
      (by rw [hr]; norm_num <;> omega)
    norm_num at h3 h5
    rw [h3, h5] at ht
    left; exact ⟨hr, by norm_num at ht; exact ht, h3, h5⟩
  · have h3 := symbol_of_square_class (m := 3) hp (by decide) (by omega) 2 x
      (by rw [hr]; norm_num <;> omega)
    have h5 := symbol_of_square_class (m := 5) hp (by decide) (by omega) 2 x
      (by rw [hr]; norm_num <;> omega)
    norm_num at h3 h5
    rw [h3, h5] at ht
    right; left; exact ⟨hr, by norm_num at ht; exact ht, h3, h5⟩
  · have h3 := symbol_of_square_class (m := 3) hp (by decide) (by omega) 10 y
      (by rw [hr]; norm_num <;> omega)
    have h5 := symbol_of_square_class (m := 5) hp (by decide) (by omega) 3 x
      (by rw [hr]; norm_num <;> omega)
    norm_num at h3 h5
    rw [h3, h5] at ht
    right; right; left; exact ⟨hr, by norm_num at ht; exact ht, h3, h5⟩
  · have h3 := symbol_of_square_class (m := 3) hp (by decide) (by omega) 5 x
      (by rw [hr]; norm_num <;> omega)
    have h5 := symbol_of_square_class (m := 5) hp (by decide) (by omega) 6 y
      (by rw [hr]; norm_num <;> omega)
    norm_num at h3 h5
    rw [h3, h5] at ht
    right; right; right; exact ⟨hr, by norm_num at ht; exact ht, h3, h5⟩

end Q494
