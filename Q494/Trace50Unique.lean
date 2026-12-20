import Q494.SchwarzLog

namespace Q494
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

theorem trace50_coeff_unique (F : PowerSeries K)
    (hl : franelL schwarzEuler X F = 0) (n : ℕ) :
    coeff n F = coeff 0 F * (franelFourth n : K) := by
  obtain ⟨first, recF⟩ := schwarz_ordinary F hl
  induction n using Nat.twoStepInduction with
  | zero => simp [franelFourth_initial.1]
  | one =>
    rw [franelFourth_initial.2]
    push_cast
    linear_combination first
  | more n ih0 ih1 =>
    have e := recF n
    rw [ih0, ih1] at e
    have r := congrArg (fun z : ℤ => (z : K)) (franelFourth_recurrence n)
    push_cast at r
    have hn : ((n : K) + 2)^3 ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast (show n + 2 ≠ 0 by omega)
    apply mul_left_cancel₀ hn
    linear_combination e - (coeff 0 F) * r

theorem trace50_unique (F : PowerSeries K) (hf : coeff 0 F = 1)
    (hl : franelL schwarzEuler X F = 0) :
    F = PowerSeries.mk (fun n => (franelFourth n : K)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, trace50_coeff_unique F hl n, hf, one_mul]

end Q494
