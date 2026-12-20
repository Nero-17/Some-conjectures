import Mathlib

namespace Q494.Eta
open Complex Filter Function
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

def branchZ (τ : ℂ) := Periodic.qParam 1 (τ/3)
def branchW : ℂ := exp (2 * π * I / 3)

theorem branchW_cube : branchW ^ 3 = 1 := by
  rw [branchW, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

theorem branchW_ne_one : branchW ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : (3 : ℂ) * (k : ℂ) = 1 := by
    have hn : (2 : ℂ) * π * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero
    apply mul_right_cancel₀ hn
    linear_combination -3 * hk
  have hk'' : (3 : ℤ) * k = 1 := by exact_mod_cast hk'
  omega

theorem branchW_quad : branchW ^ 2 + branchW + 1 = 0 := by
  apply (mul_eq_zero.mp (show (branchW - 1) * (branchW ^ 2 + branchW + 1) = 0 by
    linear_combination branchW_cube)).resolve_left (sub_ne_zero.mpr branchW_ne_one)

theorem branchQ_base (τ : ℂ) : Periodic.qParam 1 τ = branchZ τ ^ 3 := by
  simp only [branchZ, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem branchQ_inf (τ : ℂ) : Periodic.qParam 1 (3*τ) = branchZ τ ^ 9 := by
  simp only [branchZ, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem branchQ_one (τ : ℂ) : Periodic.qParam 1 ((τ+1)/3) = branchW * branchZ τ := by
  simp only [branchW, branchZ, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

theorem branchQ_two (τ : ℂ) : Periodic.qParam 1 ((τ+2)/3) = branchW ^ 2 * branchZ τ := by
  simp only [branchW, branchZ, Periodic.qParam, ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem branchZ_eq (τ : ℂ) : branchZ τ = Periodic.qParam 3 τ := by
  unfold branchZ Periodic.qParam
  congr 1
  push_cast
  ring

theorem branchZ_tendsto :
    Tendsto (fun τ : UpperHalfPlane => branchZ τ) atImInfty (𝓝 0) := by
  simp only [branchZ_eq]
  exact qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 3)

end
end Q494.Eta
