import Mathlib

namespace Q494
open PowerSeries

theorem schwarz_degree {K L : Type*} [Field K] [Field L]
    (P : Polynomial K) (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (A : PowerSeries K)
    (h : (ι X)^16 * P.eval₂ (ι.comp C) (((ι X)^4)⁻¹) = ι A) :
    P.natDegree ≤ 4 := by
  by_contra! hd
  have hP : P ≠ 0 := by
    intro e
    simp [e] at hd
  have hx : ι X ≠ 0 := fun e => PowerSeries.X_ne_zero (hi (e.trans (map_zero ι).symm))
  have he := congrArg (Polynomial.eval₂RingHom (ι.comp C) (((ι X)^4)⁻¹))
    P.as_sum_range_C_mul_X_pow
  simp only [map_sum, map_mul, map_pow] at he
  have eval_apply (Q : Polynomial K) :
      Polynomial.eval₂RingHom (ι.comp C) (((ι X)^4)⁻¹) Q =
        Q.eval₂ (ι.comp C) (((ι X)^4)⁻¹) := rfl
  simp only [eval_apply, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply] at he
  have eq : (∑ i ∈ Finset.range (P.natDegree+1),
      C (P.coeff i) * (X^4)^(P.natDegree-i)) = (X^4)^(P.natDegree-4) * A := by
    apply hi
    simp only [map_sum, map_mul, map_pow]
    rw [← h, ← mul_assoc, show (ι X)^16 = ((ι X)^4)^4 by ring,
      ← pow_add, Nat.sub_add_cancel hd.le, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    have hil : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
    rw [inv_pow, ← mul_assoc, mul_comm (((ι X)^4)^P.natDegree), mul_assoc,
      ← div_eq_mul_inv]
    congr 1
    rw [eq_div_iff (pow_ne_zero i (pow_ne_zero 4 hx)), ← pow_add, Nat.sub_add_cancel hil]
  have hc := congrArg (constantCoeff (R := K)) eq
  simp only [map_sum, map_mul, map_pow, constantCoeff_C, constantCoeff_X] at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self,
    pow_zero, mul_one, zero_pow (by decide : 4 ≠ 0),
    zero_pow (by omega : P.natDegree - 4 ≠ 0), zero_mul] at hc
  · exact (Polynomial.leadingCoeff_ne_zero.mpr hP) hc
  · intro i hi'
    rw [zero_pow (by decide : 4 ≠ 0),
      zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi')).ne', mul_zero]

end Q494

