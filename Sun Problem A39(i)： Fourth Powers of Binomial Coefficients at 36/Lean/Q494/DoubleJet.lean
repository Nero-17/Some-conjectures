import Q494.DoublePE
import Q494.PrimeJoin

namespace Q494
open Polynomial

private theorem doubleEval_monomial {p : ℕ} (a : ZMod (p^2)) (n : ℕ) (z : ℤ) :
    doubleEval a (monomial n z) = (z : ZMod (p^2)) * a^n := by
  change Polynomial.eval₂ (Int.castRingHom _) a (monomial n z) = _
  rw [Polynomial.eval₂_monomial]
  all_goals rfl

private theorem doubleEuler_monomial (n : ℕ) (z : ℤ) :
    franelEuler (monomial n z) = monomial n ((n : ℤ)*z) := by
  ext k
  rw [franelEuler_coeff, coeff_monomial, coeff_monomial]
  by_cases h : n = k
  · subst k
    simp
  · simp [h, Ne.symm h]

private theorem doubleFourth_cast (m n : ℕ) : (franelFourth n : ZMod m) = franelCoeff m n := by
  simp [franelFourth, franelCoeff]

theorem doubleEval_franelA (p : ℕ) :
    doubleEval (36 : ZMod (p^2))⁻¹ (franelA p) = franelJet (p^2) p 0 franelCoeff := by
  simp only [franelA, map_sum, doubleEval_monomial, doubleFourth_cast, franelJet, pow_zero,
    one_mul]

theorem doubleEval_franelEulerA (p : ℕ) :
    doubleEval (36 : ZMod (p^2))⁻¹ (franelEuler (franelA p)) =
      franelJet (p^2) p 1 franelCoeff := by
  simp only [franelA, map_sum, doubleEuler_monomial, doubleEval_monomial, Int.cast_mul,
    Int.cast_natCast, doubleFourth_cast, franelJet, pow_one]

end Q494
