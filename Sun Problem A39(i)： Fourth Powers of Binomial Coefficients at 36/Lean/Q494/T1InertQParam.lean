import Q494.ModularLevel
import Q494.EtaQExpansion

namespace Q494.Modular
open Function

theorem inertQ_pow31 (z : ℂ) :
    Periodic.qParam 1 z = Periodic.qParam 1 (z / 31) ^ 31 := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem inertQ_some (z : ℂ) (j : ZMod 31) :
    Periodic.qParam 1 (fracAct (hecke 31 (some j)) z) =
      Periodic.qParam 1 (1 / 31) ^ j.val * Periodic.qParam 1 (z / 31) := by
  have h : fracAct (hecke 31 (some j)) z = (z + j.val) / 31 := by
    norm_num [hecke, fracAct, rowValue]
  rw [h]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem inertQ_none (z : ℂ) :
    Periodic.qParam 1 (fracAct (hecke 31 none) z) =
      Periodic.qParam 1 (z / 31) ^ (31 ^ 2 : ℕ) := by
  have h : fracAct (hecke 31 none) z = 31 * z := by
    norm_num [hecke, fracAct, rowValue]
  rw [h]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem inertQ_root31 : Periodic.qParam 1 (1 / 31) ^ 31 = 1 := by
  rw [← inertQ_pow31]
  simpa [Periodic.qParam] using Complex.exp_two_pi_mul_I

end Q494.Modular
