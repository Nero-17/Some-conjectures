import Q494.DoubleJoin

namespace Q494
open Polynomial

noncomputable def wmA (p : ℕ) :=
  (franelA p).map (Int.castRingHom (ZMod (p^2)))

noncomputable def wmB (p : ℕ) : (ZMod (p^2))[X] :=
  ∑ n ∈ Finset.range p, Polynomial.monomial n (logCoeff (p^2) n)

noncomputable def wmTheta (p : ℕ) (P : (ZMod (p^2))[X]) :=
  X * derivative P

theorem wmA_red (p : ℕ) :
    (wmA p).map (doubleRed p) = (franelA p).map (Int.castRingHom (ZMod p)) := by
  ext n
  simp [wmA, coeff_map]

theorem wmB_red (p : ℕ) :
    (wmB p).map (doubleRed p) = doubleLog p := by
  ext n
  rw [coeff_map]
  change doubleRed p (Polynomial.lcoeff (ZMod (p^2)) n
    (∑ i ∈ Finset.range p, Polynomial.monomial i (logCoeff (p^2) i))) =
    Polynomial.lcoeff (ZMod p) n
      (∑ i ∈ Finset.range p, Polynomial.monomial i (doubleRed p (logCoeff (p^2) i)))
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change doubleRed p ((Polynomial.monomial i (logCoeff (p^2) i)).coeff n) =
    (Polynomial.monomial i (doubleRed p (logCoeff (p^2) i))).coeff n
  by_cases h : i = n <;> simp [coeff_monomial, h]

theorem wmTheta_red (p : ℕ) (P : (ZMod (p^2))[X]) :
    (wmTheta p P).map (doubleRed p) = doubleTheta p (P.map (doubleRed p)) := by
  change (X * derivative P).map (doubleRed p) = X * derivative (P.map (doubleRed p))
  rw [Polynomial.map_mul, map_X, derivative_map]

theorem wmSigma_red (p : ℕ) :
    ((wmA p).comp (X^p)).map (doubleRed p) =
      ((franelA p).map (Int.castRingHom (ZMod p))).comp (X^p) := by
  rw [Polynomial.map_comp, wmA_red, Polynomial.map_pow, map_X]

end Q494
