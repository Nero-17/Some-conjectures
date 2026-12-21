import Q494.T1InertQParam

namespace Q494.Modular
open Filter Function
open scoped Topology

private theorem inert_im_tendsto :
    Tendsto Complex.im (comap Complex.im atTop) atTop :=
  tendsto_comap

theorem inert_cusp_tendsto (i : Option (ZMod 31)) :
    Tendsto (fun w : ℂ => fracAct (hecke 31 i) w)
      (comap Complex.im atTop) (comap Complex.im atTop) := by
  apply tendsto_comap_iff.mpr
  cases i with
  | none =>
    have he : Complex.im ∘ (fun w : ℂ => fracAct (hecke 31 none) w) =
        fun w : ℂ => 31 * w.im := by
      funext w
      norm_num [Function.comp_def, fracAct, rowValue, hecke, Complex.mul_im]
    rw [he]
    exact inert_im_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 31)
  | some j =>
    have he : Complex.im ∘ (fun w : ℂ => fracAct (hecke 31 (some j)) w) =
        fun w : ℂ => (1 / 31 : ℝ) * w.im := by
      funext w
      have h : fracAct (hecke 31 (some j)) w = (w + j.val) / (↑(31 : ℝ) : ℂ) := by
        norm_num [hecke, fracAct, rowValue]
      rw [Function.comp_apply, h, Complex.div_ofReal_im]
      rw [Complex.add_im, Complex.natCast_im, add_zero]
      ring
    rw [he]
    exact inert_im_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 31)

theorem inert_q_tendsto :
    Tendsto (fun w : ℂ => Periodic.qParam 1 (w / 31))
      (comap Complex.im atTop) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : (fun w : ℂ => ‖Periodic.qParam 1 (w / 31)‖) =
      fun w : ℂ => Real.exp (-((2 * Real.pi / 31) * w.im)) := by
    funext w
    unfold Periodic.qParam
    rw [Complex.norm_exp]
    congr 1
    push_cast
    rw [show (31 : ℂ) = ↑(31 : ℝ) by norm_num]
    simp [Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [he]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (inert_im_tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi / 31)))

end Q494.Modular
