import Mathlib

namespace Q494.Modular

open Filter Set Topology

theorem axis_deriv_ne_zero (u : ℂ → ℂ) (y : ℝ) (hy : 0 < y)
    (hu : DifferentiableAt ℂ u (Complex.I * (y : ℂ)))
    (hpos : 0 < (u (Complex.I * (y : ℂ))).re)
    (hm : ∀ a b : ℝ, 0 < a → a ≤ b →
      Real.exp (-2 * Real.pi * a) * (u (Complex.I * (a : ℂ))).re ≤
      Real.exp (-2 * Real.pi * b) * (u (Complex.I * (b : ℂ))).re) :
    deriv u (Complex.I * (y : ℂ)) ≠ 0 := by
  intro hz
  have hc : HasDerivAt (fun z : ℂ => u (Complex.I * z)) 0 (y : ℂ) := by
    simpa only [Function.comp_def, hz, zero_mul] using
      hu.hasDerivAt.comp (y : ℂ) ((hasDerivAt_id' (y : ℂ)).const_mul Complex.I)
  have hr : HasDerivAt (fun t : ℝ => (u (Complex.I * (t : ℂ))).re) 0 y := by
    simpa using hc.real_of_complex
  have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * Real.pi * t))
      (Real.exp (-2 * Real.pi * y) * (-2 * Real.pi)) y := by
    simpa using ((hasDerivAt_id' y).const_mul (-2 * Real.pi)).exp
  have ht := (hasDerivAt_iff_tendsto_slope.mp (he.mul hr)).mono_left
    (show 𝓝[>] y ≤ 𝓝[≠] y from nhdsWithin_mono y (by
      intro t ht
      exact ne_of_gt ht))
  have hs : ∀ᶠ t in 𝓝[>] y, 0 ≤ slope (fun s : ℝ =>
      Real.exp (-2 * Real.pi * s) * (u (Complex.I * (s : ℂ))).re) y t := by
    filter_upwards [show Set.Ioi y ∈ 𝓝[>] y from self_mem_nhdsWithin] with t ht
    have hyt : y < t := ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hm y t hy hyt.le)) (sub_nonneg.mpr hyt.le)
  have hn := ge_of_tendsto ht hs
  simp only [mul_zero, add_zero] at hn
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos))
    hpos)

end Q494.Modular
