import Q494.PBridge

namespace Q494
open Polynomial

theorem franelEA_top_eq (p : ℕ) (hp : p.Prime) :
    (franelE franelEuler X (franelA p)).coeff (2*p) =
      -4*(16*(p : ℤ)^2-1)*franelFourth (p-1)^2 := by
  have hpos := hp.pos
  apply mul_left_cancel₀ (show ((2*p : ℕ) : ℤ) ≠ 0 by positivity)
  rw [franelEA_derivative, mul_assoc, show (2 : ℤ[X]) = C 2 by simp,
    coeff_C_mul, coeff_mul, Finset.sum_eq_single (p-1,p+1)]
  · simp only [franelA_coeff, franelLA_coeff p hp, if_pos (show p-1 < p by omega),
      if_neg (show p+1 ≠ p by omega), if_true, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rintro ⟨i,j⟩ hij hne
    have hs : i+j = 2*p := Finset.mem_antidiagonal.mp hij
    change (franelA p).coeff i * (franelL franelEuler X (franelA p)).coeff j = 0
    by_cases hi : i < p
    · have hj : j ≠ p+1 := by
        intro he
        exact hne (Prod.ext (by dsimp; omega) he)
      rw [franelLA_coeff p hp, if_neg (show j ≠ p by omega), if_neg hj, mul_zero]
    · rw [franelA_coeff, if_neg hi, zero_mul]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (show p-1+(p+1) = 2*p by omega))).elim

theorem franelEA_top (p : ℕ) (hp : p.Prime) :
    (p : ℤ)^2 ∣ (franelE franelEuler X (franelA p)).coeff (2*p) := by
  rw [franelEA_top_eq p hp]
  exact franelE_exception_top _ _ _ (franelFourth_pred_dvd p hp)

end Q494
