import Q494.T1SplitCMJoin

namespace Q494.Modular

theorem cm_root_factors {p : ℕ} (hp : p.Prime) (h : 7 < p)
    {g c x y χ : ℤ} (hc : g*c = 30) (he : (p : ℤ) = g*x^2 + c*y^2)
    (hl : cmLabel g χ) (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0)
    (hs : cmSignLaw p H) :
    ∃ i j : Option (ZMod p), ∀ z : ℂ,
      (z - traceRoot p H (hecke p i) (cmRadical/10)) *
      (z - traceRoot p H (hecke p j) (cmRadical/10)) =
      z^2 - 2 * (χ : ℂ) * ((g : ℂ)*(x : ℂ)^2 - (c : ℂ)*(y : ℂ)^2) * z +
        (p : ℂ)^2 := by
  obtain ⟨i, hi⟩ := cm_actual_root hp h hc he hl H hh hs
  have he' : (p : ℤ) = g*x^2 + c*(-y)^2 := by rw [neg_sq, he]
  obtain ⟨j, hj⟩ := cm_actual_root hp h hc he' hl H hh hs
  have hχ : (χ : ℂ)^2 = 1 := by
    rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hgc : (g : ℂ)*(c : ℂ) = 30 := by exact_mod_cast hc
  have hn : (p : ℂ) = (g : ℂ)*(x : ℂ)^2 + (c : ℂ)*(y : ℂ)^2 := by
    exact_mod_cast he
  refine ⟨i, j, fun z => ?_⟩
  rw [hi, hj, Int.cast_neg, neg_sq, hn]
  linear_combination
    ((g : ℂ)*(x : ℂ)^2 + (c : ℂ)*(y : ℂ)^2)^2 * hχ -
    4 * (χ : ℂ)^2 * (x : ℂ)^2 * (y : ℂ)^2 * cmRadical_sq -
    4 * (χ : ℂ)^2 * (x : ℂ)^2 * (y : ℂ)^2 * hgc

end Q494.Modular
