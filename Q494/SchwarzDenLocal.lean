import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Q494
open PowerSeries

theorem schwarz_den_local {K L : Type*} [Field K] [Field L]
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (A B : Polynomial K) (a : K) (T V : PowerSeries K)
    (hT : constantCoeff T = a)
    (h : ι V * B.eval₂ (ι.comp C) (ι T) = A.eval₂ (ι.comp C) (ι T))
    (hb : B.eval a = 0) : A.eval a = 0 := by
  have liftEval (P : Polynomial K) :
      ι (P.eval₂ C T) = P.eval₂ (ι.comp C) (ι T) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval₂_add]
    | monomial n c => simp [Polynomial.eval₂_monomial]
  have constEval (P : Polynomial K) :
      constantCoeff (P.eval₂ C T) = P.eval a := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
    | monomial n c => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial, hT]
  rw [← liftEval B, ← liftEval A, ← map_mul] at h
  have hc := congrArg (constantCoeff : PowerSeries K →+* K) (hi h)
  rw [map_mul, constEval B, constEval A, hb, mul_zero] at hc
  exact hc.symm

end Q494
