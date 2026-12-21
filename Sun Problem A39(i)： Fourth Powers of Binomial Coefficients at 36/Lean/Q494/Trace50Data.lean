import Q494.Trace50Reduction
import Q494.DigitTraceFinal
import Q494.DigitWDeriv
import Q494.CuspParamInt

namespace Q494
open PowerSeries

set_option maxHeartbeats 1800000 in
theorem trace50_data (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ))
    (v : PowerSeries ℤ) (hv : v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1) :
    let f := PowerSeries.map (Int.castRingHom (ZMod (p^2)))
    let B := f a.B
    let S := f a.S
    let F := PowerSeries.mk (franelCoeff (p^2))
    constantCoeff B = 1 ∧
    f (a.B * subst (X*a.B) a.F) = B * subst (X*B) F ∧
    f v * subst (X^p) (B * subst (X*B) F) = 1 ∧
    constantCoeff S = 1 ∧ S^2 = franelD X ∧
    digitTheta (X*B) = X*B * subst (X*B) F * subst (X*B) S := by
  intro f B S F
  have hF : f a.F = F := trace50_F p a ha
  have hsub (t g : PowerSeries ℤ) (ht : constantCoeff t = 0) :
      f (subst t g) = subst (f t) (f g) :=
    PowerSeries.map_subst (h := Int.castRingHom (ZMod (p^2)))
      (PowerSeries.HasSubst.of_constantCoeff_zero ht) g
  have ht : constantCoeff (X*a.B) = 0 := by simp
  have hx : f X = X := PowerSeries.map_X _
  have hu : f (a.B * subst (X*a.B) a.F) = B * subst (X*B) F := by
    rw [map_mul, hsub _ _ ht, map_mul, hx, hF]
  refine ⟨?_, hu, ?_, ?_, ?_, ?_⟩
  · unfold B f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      a.b0, map_one]
  · have h := congrArg f hv
    have hz : constantCoeff ((X : PowerSeries ℤ)^p) = 0 := by
      rw [map_pow, constantCoeff_X, zero_pow (by omega : p ≠ 0)]
    rw [map_mul, hsub _ _ hz, map_pow, hx, hu, map_one] at h
    exact h
  · unfold S f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      a.s0, map_one]
  · unfold S franelD
    rw [← map_pow, a.hs]
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, hx]
    ring
  · have h := congrArg f a.hdelta
    have hd : f (digitTheta (X*a.B)) = digitTheta (f (X*a.B)) :=
      digit_theta_map _ _
    simp only [hd, map_mul, hx, hsub _ _ ht, hF] at h
    exact h

end Q494
