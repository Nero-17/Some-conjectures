import Q494.SunHecke
import Q494.SunEta

namespace Q494.Modular

theorem digit_root_none (p : ℕ) (hp : 0 < p) (H : ℂ → ℂ) (z : ℂ) :
    traceRoot (p : ℂ) H (hecke p none) z = H z / H ((p : ℂ)*z) := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [traceRoot, slashTwo, fracAct, rowValue, hecke, Matrix.det_fin_two,
    mul_div_mul_left _ _ hn]

theorem digit_root_some (p : ℕ) (hp : 0 < p) (H : ℂ → ℂ) (j : ZMod p) (z : ℂ) :
    traceRoot (p : ℂ) H (hecke p (some j)) z =
      (p : ℂ)^2 * H z / H ((z + (j.val : ℂ))/(p : ℂ)) := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h (a b : ℂ) : (p : ℂ)*a / ((p : ℂ)/(p : ℂ)^2*b) = (p : ℂ)^2*a/b := by
    rw [show (p : ℂ)/(p : ℂ)^2*b = (p : ℂ)*(b/(p : ℂ)^2) by ring,
      mul_div_mul_left _ _ hn, div_div_eq_mul_div, mul_comm a]
  simp [traceRoot, slashTwo, fracAct, rowValue, hecke, Matrix.det_fin_two, h]

end Q494.Modular
