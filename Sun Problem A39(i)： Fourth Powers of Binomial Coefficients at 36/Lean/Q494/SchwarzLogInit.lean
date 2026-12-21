import Q494.SchwarzOrdinary

namespace Q494
open PowerSeries

theorem schwarz_log_init {K : Type*} [Field K] [CharZero K]
    (U V : PowerSeries K) (huv : U * V = 1) :
    ∃ R : PowerSeries K, coeff 0 R = 0 ∧ schwarzEuler U = U * schwarzEuler R := by
  let R : PowerSeries K := PowerSeries.mk fun n =>
    coeff n (V * schwarzEuler U) / (n : K)
  refine ⟨R, by simp [R], ?_⟩
  have h : schwarzEuler R = V * schwarzEuler U := by
    ext n
    rw [schwarzEuler_coeff]
    by_cases hn : n = 0
    · subst n
      change ((0 : ℕ) : K) * coeff 0 R = coeff 0 (V * (X * derivative K U))
      rw [mul_left_comm, schwarz_X_zero]
      simp
    · have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [R, coeff_mk, mul_div_cancel₀ _ hn']
  rw [h, ← mul_assoc, huv, one_mul]

end Q494
