import Q494.DoubleMap
import Q494.PrimeJoin

namespace Q494
open Polynomial

theorem doubleEvalRing_apply {p : ℕ} (a : ZMod p) (P : (ZMod p)[X]) :
    Polynomial.evalRingHom a P = P.eval a := rfl

noncomputable def doubleLog (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range p, Polynomial.monomial n (doubleRed p (logCoeff (p^2) n))

theorem doubleLog_eval (p : ℕ) :
    (doubleLog p).eval (doubleRed p ((36 : ZMod (p^2))⁻¹)) =
      doubleRed p (franelJet (p^2) p 0 logCoeff) := by
  rw [doubleLog, ← doubleEvalRing_apply, map_sum, franelJet, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [doubleEvalRing_apply, ← C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X,
    pow_zero, one_mul, map_mul, map_pow]

theorem doubleTheta_doubleLog_eval (p : ℕ) :
    (doubleTheta p (doubleLog p)).eval (doubleRed p ((36 : ZMod (p^2))⁻¹)) =
      doubleRed p (franelJet (p^2) p 1 logCoeff) := by
  rw [doubleLog, map_sum, ← doubleEvalRing_apply, map_sum, franelJet, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [doubleEvalRing_apply, ← C_mul_X_pow_eq_monomial, pow_one,
    map_mul (doubleRed p), map_mul (doubleRed p), map_natCast (doubleRed p),
    map_pow (doubleRed p)]
  change (X * derivative (C _ * X ^ n)).eval _ = _
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, eval_mul, eval_X, eval_C, eval_pow, pow_succ]
    ring

end Q494
