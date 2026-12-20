import Q494.SchwarzMap

namespace Q494
open PowerSeries
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

private theorem schwarz_eval₂_apply {R : Type*} [CommRing R]
    (f : PowerSeries K →+* R) (P : Polynomial K) (z : PowerSeries K) :
    f (P.eval₂ C z) = P.eval₂ (f.comp C) (f z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n a => simp [Polynomial.eval₂_monomial, RingHom.comp_apply]

private theorem schwarz_eval₂_const (P : Polynomial K) (a : K) :
    constantCoeff (P.eval₂ C (C a + X^2)) = P.eval a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n b => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

set_option maxHeartbeats 1000000 in
theorem schwarz_local_finite (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (B : PowerSeries K) (P : Polynomial K) (a : K)
    (h : let w := ι X
         let j := ι.comp C
         (w^2*ι B+3/2)*((j a+w^2)*(-12-128*j a-64*w^2))^2 =
           4*P.eval₂ j (j a+w^2)) :
    P.eval a = 3/8*(a*(-12-128*a))^2 := by
  dsimp only [RingHom.comp_apply] at h
  have h' : (X^2*B+C (3/2))*((C a+X^2)*(-12-128*C a-64*X^2))^2 =
      4*P.eval₂ C (C a+X^2) := by
    apply hi
    rw [map_mul, map_mul ι 4, schwarz_eval₂_apply]
    have hc : ι (C (3/2)) = 3/2 := by
      change (ι.comp C) (3/2) = _
      rw [map_div₀, map_ofNat, map_ofNat]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat, hc]
    exact h
  have h₀ := congrArg (constantCoeff : PowerSeries K →+* K) h'
  rw [map_mul, map_mul _ 4, schwarz_eval₂_const] at h₀
  simp [map_ofNat] at h₀
  linear_combination -1/4 * h₀

set_option maxHeartbeats 1000000 in
private theorem schwarz_local_infty_expanded (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (B : PowerSeries K) (P : Polynomial K)
    (h : let w := ι X
         let j := ι.comp C
         (w^2*ι B+15/2)*(w^8-12*w^4-64)^2 =
           16*(j (P.coeff 0)*w^16+j (P.coeff 1)*w^12+j (P.coeff 2)*w^8+
             j (P.coeff 3)*w^4+j (P.coeff 4))) :
    P.coeff 4 = (15/32)*64^2 := by
  dsimp only [RingHom.comp_apply] at h
  have h' : (X^2*B+C (15/2))*(X^8-12*X^4-64)^2 =
      16*(C (P.coeff 0)*X^16+C (P.coeff 1)*X^12+C (P.coeff 2)*X^8+
        C (P.coeff 3)*X^4+C (P.coeff 4)) := by
    apply hi
    have hc : ι (C (15/2)) = 15/2 := by
      change (ι.comp C) (15/2) = _
      rw [map_div₀, map_ofNat, map_ofNat]
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, hc]
    exact h
  have h₀ := congrArg (constantCoeff : PowerSeries K →+* K) h'
  simp [map_ofNat] at h₀
  linear_combination -1/16 * h₀

set_option maxHeartbeats 1500000 in
theorem schwarz_local_infty (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (B : PowerSeries K) (P : Polynomial K) (hdeg : P.natDegree ≤ 4)
    (h : let w := ι X
         let j := ι.comp C
         (w^2*ι B+15/2)*(w^8-12*w^4-64)^2 =
           16*(w^16 * P.eval₂ j ((w^4)⁻¹))) :
    P.coeff 4 = (15/32)*64^2 := by
  have hw : ι X ≠ 0 := by
    intro hz
    exact PowerSeries.X_ne_zero (hi (hz.trans (map_zero ι).symm))
  have hexp : P = Polynomial.C (P.coeff 4) * Polynomial.X^4 +
      Polynomial.C (P.coeff 3) * Polynomial.X^3 +
      Polynomial.C (P.coeff 2) * Polynomial.X^2 +
      Polynomial.C (P.coeff 1) * Polynomial.X^1 +
      Polynomial.C (P.coeff 0) * Polynomial.X^0 := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
      split_ifs <;> first | omega | simp
  apply schwarz_local_infty_expanded ι hi B P
  dsimp only at h ⊢
  rw [h]
  congr 1
  conv_lhs => rw [hexp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  field_simp <;> ring

end Q494
