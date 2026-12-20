import Q494.SchwarzLog
import Q494.DigitTraceRatFG

namespace Q494

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

theorem trace50_franel_coeff (F : PowerSeries K)
    (hf : coeff 0 F = 1) (hl : franelL schwarzEuler X F = 0) (n : ℕ) :
    coeff n F = (franelFourth n : K) := by
  obtain ⟨first, ordinary⟩ := schwarz_ordinary F hl
  induction n using Nat.twoStepInduction with
  | zero => simp [hf, franelFourth_initial.1]
  | one =>
    rw [hf] at first
    rw [franelFourth_initial.2]
    push_cast
    linear_combination first
  | more n ih0 ih1 =>
    have e := ordinary n
    rw [ih0, ih1] at e
    have r := congrArg (fun z : ℤ => (z : K)) (franelFourth_recurrence n)
    push_cast at r
    have nz : ((n : K) + 2)^3 ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast (show n + 2 ≠ 0 by omega)
    apply mul_left_cancel₀ nz
    linear_combination e - r

theorem trace50_franel_series (F : PowerSeries K)
    (hf : coeff 0 F = 1) (hl : franelL schwarzEuler X F = 0) :
    F = PowerSeries.mk (fun n => (franelFourth n : K)) := by
  ext n
  rw [coeff_mk]
  exact trace50_franel_coeff F hf hl n

theorem trace50_franel_rat (p : ℕ) (F : PowerSeries ℚ)
    (hf : coeff 0 F = 1) (hl : franelL schwarzEuler X F = 0) :
    DigitRat p F (PowerSeries.mk (franelCoeff (p^2))) := by
  rw [trace50_franel_series F hf hl]
  exact digit_rat_F p

end Q494
