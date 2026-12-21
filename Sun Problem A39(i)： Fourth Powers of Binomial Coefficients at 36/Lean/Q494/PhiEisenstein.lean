import Q494.Newton

open Polynomial

noncomputable section
namespace Q494.PhiEisenstein

variable (k : Type*) [Field k]

def original : k[X][X] := Newton.phi (C (X : k[X])) X

def shifted : k[X][X] := taylor (12 : k[X]) (original k)

theorem expansion :
    shifted k =
      X^4 + C ((X : k[X]) * (-X^2 + 12*X + 18)) * X^3
        + C ((X : k[X]) * (-24*X^2 + 819*X + 936)) * X^2
        + C ((X : k[X]) * (-126*X^2 + 14760*X + 5120)) * X
        + C ((X : k[X]) * (X^3 + 168*X^2 + 80784*X - 49152)) := by
  change (taylorEquiv (12 : k[X])).toRingEquiv.toRingHom
    (Newton.phi (C (X : k[X])) X) = _
  rw [Newton.map_phi]
  change Newton.phi (taylor (12 : k[X]) (C X)) (taylor (12 : k[X]) X) = _
  rw [taylor_C, taylor_X]
  simp only [Newton.phi, map_mul, map_add, map_neg, map_sub, map_pow, map_ofNat]
  ring

theorem degree_four : (shifted k).natDegree = 4 := by
  have hc : (shifted k).coeff 4 = 1 := by
    rw [expansion]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [expansion]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> first | omega | simp
  · exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem shifted_monic : (shifted k).Monic := by
  rw [Monic, leadingCoeff, degree_four, expansion]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem prime_ideal : (Ideal.span {(X : k[X])}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

theorem eisenstein (h : (49152 : k) ≠ 0) :
    (shifted k).IsEisensteinAt (Ideal.span {(X : k[X])}) := by
  apply (shifted_monic k).isEisensteinAt_of_mem_of_notMem (prime_ideal k).ne_top
  · intro n hn
    rw [degree_four] at hn
    rw [Ideal.mem_span_singleton, expansion]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    interval_cases n <;> norm_num <;> exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, expansion]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    intro hd
    obtain ⟨q, hq⟩ := hd
    rw [show (X : k[X])^2 * q = X * (X * q) by ring] at hq
    have he := congrArg (eval (0 : k)) (mul_left_cancel₀ X_ne_zero hq)
    simp at he
    exact h he

theorem shifted_irreducible (h : (49152 : k) ≠ 0) : Irreducible (shifted k) :=
  (eisenstein k h).irreducible (prime_ideal k) (shifted_monic k).isPrimitive
    (by rw [degree_four]; decide)

theorem original_irreducible (h : (49152 : k) ≠ 0) : Irreducible (original k) := by
  exact (MulEquiv.irreducible_iff (taylorEquiv (12 : k[X])).toMulEquiv).mp
    (shifted_irreducible k h)

end Q494.PhiEisenstein
