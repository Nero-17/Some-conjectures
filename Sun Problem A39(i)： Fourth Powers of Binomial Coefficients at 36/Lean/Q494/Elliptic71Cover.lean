import Q494.Elliptic71
import Q494.Elliptic71Orbit
import Q494.Elliptic71Reduce

namespace Q494

theorem elliptic71_cover (a b c d : ℤ) (z : ℂ) (hz : 0 < z.im)
    (hc : 0 < c) (hdet : a*d-b*c = 1) (hl : 10 ∣ c)
    (hell : (a+d)^2 < 4) (hfix : a*z+b = z*(c*z+d)) :
    ∃ r p q s t : ℤ, (r = 3 ∨ r = -3) ∧ p*t-q*s = 1 ∧ 10 ∣ s ∧
      (p : ℂ) * ((r + Complex.I) / 10) + q =
      z * (s * ((r + Complex.I) / 10) + t) := by
  have ht := Modular.elliptic71_trace a b c d hdet hl hell
  have hda : d = -a := by omega
  subst d
  have hd : -a^2-b*c = 1 := by linear_combination hdet
  have hd' : -(a : ℂ)^2-(b : ℂ)*c = 1 := by exact_mod_cast hd
  push_cast at hfix
  have hp : (c*z-a-Complex.I)*(c*z-a+Complex.I) = 0 := by
    linear_combination -(c : ℂ)*hfix - hd' - Complex.I_sq
  have he : z = (a + Complex.I) / (c : ℂ) := by
    rcases mul_eq_zero.mp hp with h | h
    · apply (eq_div_iff (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0)).2
      linear_combination h
    · have hi := congrArg Complex.im h
      simp [Complex.mul_im] at hi
      have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
      nlinarith [mul_pos hc' hz]
  obtain ⟨x,y,hxy⟩ := elliptic71_reduce a b c hc hd
  rw [he]
  exact elliptic71_orbit a b c x y hc hd hl hxy

theorem elliptic71_all (a b c d : ℤ) (z : ℂ) (hz : 0 < z.im)
    (hdet : a*d-b*c = 1) (hl : 10 ∣ c)
    (hell : (a+d)^2 < 4) (hfix : a*z+b = z*(c*z+d)) :
    ∃ r p q s t : ℤ, (r = 3 ∨ r = -3) ∧ p*t-q*s = 1 ∧ 10 ∣ s ∧
      (p : ℂ) * ((r + Complex.I) / 10) + q =
      z * (s * ((r + Complex.I) / 10) + t) := by
  rcases lt_trichotomy 0 c with hc | hc | hc
  · exact elliptic71_cover a b c d z hz hc hdet hl hell hfix
  · have ht := Modular.elliptic71_trace a b c d hdet hl hell
    subst c
    have hd : d = -a := by omega
    subst d
    nlinarith [sq_nonneg a]
  · apply elliptic71_cover (-a) (-b) (-c) (-d) z hz (by omega)
    · linear_combination hdet
    · exact dvd_neg.mpr hl
    · rw [show -a + -d = -(a+d) by ring, neg_sq]
      exact hell
    · push_cast
      linear_combination -hfix

end Q494
