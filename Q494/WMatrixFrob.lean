import Q494.DoubleJoin

namespace Q494
open Polynomial

theorem wm_frob (p : ℕ) [Fact p.Prime] :
    franelD ((X : (ZMod p)[X])^p) = (franelD X)^p := by
  change franelD (frobenius ((ZMod p)[X]) p X) =
    frobenius ((ZMod p)[X]) p (franelD X)
  simp only [franelD, map_sub, map_one, map_mul, map_ofNat, map_pow]

theorem wm_sigma_zero (p : ℕ) [Fact p.Prime] :
    (((franelA p).map (Int.castRingHom (ZMod p))).comp (X^p)).coeff 0 ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hp.ne',
    ← coeff_zero_eq_eval_zero, coeff_map, franelA_coeff, if_pos hp]
  simp [franelFourth]

end Q494
