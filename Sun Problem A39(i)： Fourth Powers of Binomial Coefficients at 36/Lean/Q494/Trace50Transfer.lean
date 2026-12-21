import Q494.Trace50Mob
import Q494.Trace50Field
import Q494.Trace50Shift

namespace Q494
open PowerSeries Trace50Field

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem trace50_transfer {e : PowerSeries ℤ} (a : CuspIntData e)
    (R H Iseries J K P : PowerSeries ℂ)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (hi : schwarzEuler H = Iseries + H)
    (hj : schwarzEuler Iseries = J + Iseries)
    (hk : schwarzEuler J = K + J)
    (h : let f := PowerSeries.map (Int.castRingHom ℂ)
         let q := f a.Q
         let U := f a.U
         subst q H = U ∧ U ≠ 0 ∧
         2*U^2*P*(subst q Iseries)^4 =
           (U-16*q)^2*(U+4*q)^2*(3*(subst q J)^2-2*subst q K*subst q Iseries)) :
    (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 = ι P := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  let q := f a.Q
  let U := f a.U
  let g := cuspSubst q (show constantCoeff q = 0 by
    unfold q f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      a.q0, map_zero])
  obtain ⟨hH,hu,he⟩ := h
  have hg (x : PowerSeries ℂ) : g x = subst q x := cuspSubst_apply _ _ _
  change subst q H = U at hH
  rw [← hg H] at hH
  have hu' : ι U ≠ 0 := fun hz => hu (inj (hz.trans (map_zero ι).symm))
  have hx : ι X ≠ 0 := by
    intro hz
    have hz' := hl
    rw [hz, zero_mul] at hz'
    exact zero_ne_one hz'
  have ha : ι X*d (l+ι R) = 1+ι (schwarzEuler R) := by
    rw [d.map_add l (ι R), mul_add, hl, ← compat R, schwarzTheta_apply]
  have du : schwarzTheta d (ι X) (ι U) = (ι X*d (l+ι R)-1)*ι U := by
    rw [compat, ha]
    change schwarzEuler U = U * schwarzEuler R at hlog
    rw [hlog, map_mul]
    ring
  have chain (x y : PowerSeries ℂ) (hy : schwarzEuler x = y+x) :
      schwarzTheta d (ι X) (ι (g x)) = ι X*d (l+ι R)*(ι (g y)+ι (g x)) := by
    have hs : schwarzEuler (g x) = (1+schwarzEuler R)*g (schwarzEuler x) :=
      by rw [hg, hg]; exact trace50_shift a R hlog x
    rw [compat, hs, hy, map_add g, map_mul, map_add, map_one, map_add, ha]
  have hI := chain H Iseries hi
  rw [hH, du] at hI
  letI : CharZero L := ⟨by
    intro m n hmn
    apply Nat.cast_injective (R := ℂ)
    have heq : (m : PowerSeries ℂ) = (n : PowerSeries ℂ) := by
      apply inj
      rw [map_natCast, map_natCast]
      exact hmn
    simpa only [map_natCast] using congrArg (constantCoeff (R := ℂ)) heq⟩
  refine trace50_mob d Trace50Field.mul (ι X) (l+ι R) (ι U) (ι (g Iseries)) (ι (g J))
    (ι (g K)) (ι P) ht hx hu' du ?_ (chain Iseries J hj) (chain J K hk) ?_
  · linear_combination -hI
  · change 2*U^2*P*(subst q Iseries)^4 =
        (U-16*q)^2*(U+4*q)^2*(3*(subst q J)^2-2*subst q K*subst q Iseries) at he
    rw [← hg Iseries, ← hg J, ← hg K] at he
    have hq : q = X*U := by unfold q U f; rw [a.hq, map_mul, PowerSeries.map_X]
    rw [hq] at he
    have r := congrArg ι he
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at r
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : L) ≠ 0) (pow_ne_zero 2 hu'))
    unfold franelD
    linear_combination r

end Q494

