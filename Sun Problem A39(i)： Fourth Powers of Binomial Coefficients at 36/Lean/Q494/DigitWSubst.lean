import Q494.DigitWPrefix
import Q494.CuspDen

namespace Q494
open PowerSeries

theorem digit_subst_root (p : ℕ) (hp : 0 < p) (S Z : PowerSeries (ZMod (p^2)))
    (hs : S^2 = franelD PowerSeries.X) (hs0 : PowerSeries.constantCoeff S = 1) :
    let T := PowerSeries.X^p * (1 + (p : PowerSeries (ZMod (p^2)))*Z)
    (digitRed p (PowerSeries.subst T S))^2 = franelD (PowerSeries.X^p) ∧
      PowerSeries.constantCoeff (digitRed p (PowerSeries.subst T S)) = 1 := by
  intro T
  have ht : HasSubst T := by
    apply HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff T = 0
    rw [show T = X^p * (1 + (p : PowerSeries (ZMod (p^2)))*Z) from rfl,
      map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul]
  have hx : digitRed p X = X := PowerSeries.map_X _
  have hz : (p : PowerSeries (ZMod p)) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
  have hr : digitRed p T = X^p := by
    unfold T
    rw [map_mul, map_pow, hx, map_add, map_one, map_mul, map_natCast, hz,
      zero_mul, add_zero, mul_one]
  constructor
  · have h := congrArg (PowerSeries.substAlgHom (R := ZMod (p^2)) ht) hs
    simp only [franelD, map_pow, map_sub, map_one, map_mul, map_ofNat,
      PowerSeries.substAlgHom_X] at h
    rw [PowerSeries.coe_substAlgHom] at h
    rw [← map_pow, h]
    simp only [franelD, map_sub, map_one, map_mul, map_ofNat, map_pow, hr]
  · obtain ⟨L, hL⟩ := cusp_subst_tail hp (1 + (p : PowerSeries (ZMod (p^2)))*Z) S hs0
    change PowerSeries.subst T S - 1 = X^p * L at hL
    have h := congrArg (fun F => PowerSeries.constantCoeff (digitRed p F)) hL
    dsimp only at h
    rw [map_sub, map_one, map_mul, map_pow, hx, map_sub, map_one, map_mul,
      map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul] at h
    exact sub_eq_zero.mp h

end Q494
