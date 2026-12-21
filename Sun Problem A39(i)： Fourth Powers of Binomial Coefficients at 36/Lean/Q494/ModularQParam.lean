import Q494.ModularLevel
import Q494.EtaQExpansion

namespace Q494.Modular
open Function
variable {p : ℕ} [hp : Fact p.Prime]

theorem heckeQ_pow (z : ℂ) :
    Periodic.qParam 1 (z / p) ^ p = Periodic.qParam 1 z := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp

theorem heckeQ_some (z : ℂ) (j : ZMod p) :
    Periodic.qParam 1 (fracAct (hecke p (some j)) z) =
      Periodic.qParam 1 (1 / p) ^ j.val * Periodic.qParam 1 (z / p) := by
  have h : fracAct (hecke p (some j)) z = (z + j.val) / p := by
    simp [hecke, fracAct, rowValue]
  rw [h]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem heckeQ_none (z : ℂ) :
    Periodic.qParam 1 (fracAct (hecke p none) z) =
      Periodic.qParam 1 (z / p) ^ (p ^ 2 : ℕ) := by
  have h : fracAct (hecke p none) z = p * z := by
    simp [hecke, fracAct, rowValue]
  rw [h, sq, pow_mul, heckeQ_pow]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem heckeQ_primitive : IsPrimitiveRoot (Periodic.qParam 1 (1 / p)) p := by
  have e : Periodic.qParam 1 (1 / p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    unfold Periodic.qParam
    congr 1
    rw [Complex.ofReal_one, div_one]
    ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp p hp.out.ne_zero

end Q494.Modular
