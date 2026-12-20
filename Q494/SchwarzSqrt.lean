import Mathlib

namespace Q494
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def schwarzCoeff (F : PowerSeries K) : ℕ → K
  | 0 => 1
  | n+1 => (coeff (n+1) F - ∑ i ∈ Finset.range n,
      if _h : i < n then schwarzCoeff F (i+1) * schwarzCoeff F (n-i) else 0) / 2
termination_by n => n
decreasing_by all_goals omega

theorem schwarz_sqrt (F : PowerSeries K) (hF : coeff 0 F = 1) :
    ∃ v : PowerSeries K, v^2 = F := by
  refine ⟨PowerSeries.mk (schwarzCoeff F), ?_⟩
  apply PowerSeries.ext
  intro n
  rw [pow_two, coeff_mul]
  simp only [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => schwarzCoeff F i * schwarzCoeff F j)]
  cases n with
  | zero => simp [schwarzCoeff, hF]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
      show schwarzCoeff F 0 = 1 by rw [schwarzCoeff], one_mul, mul_one]
    have h : schwarzCoeff F (n+1) =
        (coeff (n+1) F - ∑ i ∈ Finset.range n,
          schwarzCoeff F (i+1) * schwarzCoeff F (n-i)) / 2 := by
      rw [schwarzCoeff]
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (Finset.mem_range.mp hi)]
    rw [h]
    ring

end Q494

