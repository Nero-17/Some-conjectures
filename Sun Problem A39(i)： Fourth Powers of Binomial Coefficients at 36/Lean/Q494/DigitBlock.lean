import Q494.T2Transport
import Q494.DigitHarmonic

namespace Q494

private theorem digit_step {R : Type*} [CommRing R] (p m x y H F : R)
    (hz : p^2 = 0) (hi : x*y = 1) :
    F*(1+p*m*H)*(m*p+x) = x*F*(1+p*m*(H+y)) := by
  linear_combination F*m^2*H*hz - F*p*m*hi

theorem digit_partial (p m n : ℕ) [Fact p.Prime] (hn : n < p) :
    (∏ i ∈ Finset.range n, ((m*p+(i+1):ℕ) : ZMod (p^2))) =
      (n.factorial : ZMod (p^2)) *
        (1 + (p : ZMod (p^2)) * (m : ZMod (p^2)) * harmonicCoeff (p^2) n) := by
  induction n with
  | zero => simp [harmonicCoeff]
  | succ n ih =>
    have hc : (n+1).Coprime p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn)).symm
    have hi : ((n+1 : ℕ) : ZMod (p^2)) * ((n+1 : ℕ) : ZMod (p^2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ (hc.pow_right 2)).isUnit
    have hz : (p : ZMod (p^2))^2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hh : harmonicCoeff (p^2) (n+1) =
        harmonicCoeff (p^2) n + ((n+1 : ℕ) : ZMod (p^2))⁻¹ := by
      unfold harmonicCoeff
      rw [Finset.sum_range_succ]
    rw [Finset.prod_range_succ, ih (by omega), Nat.factorial_succ, hh]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hi ⊢
    exact digit_step _ _ _ _ _ _ hz hi

theorem digit_full (p m : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (∏ i ∈ Finset.range (p-1), ((m*p+(i+1):ℕ) : ZMod (p^2))) =
      ((p-1).factorial : ZMod (p^2)) := by
  rw [digit_partial p m (p-1) (by omega), mul_comm (p : ZMod (p^2)) (m : ZMod (p^2)),
    mul_assoc (m : ZMod (p^2)), digit_harmonic p hp, mul_zero, add_zero, mul_one]

end Q494
