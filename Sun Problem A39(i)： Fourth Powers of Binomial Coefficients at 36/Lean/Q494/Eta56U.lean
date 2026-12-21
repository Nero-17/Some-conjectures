import Q494.Curve50Germ
import Q494.Theta24ExprBase
import Q494.T1InertGermUnit

namespace Q494.Modular
open Filter Topology Function Q494.Eta.XCert Q494.ParamGerm PowerSeries

set_option maxHeartbeats 3000000 in
theorem eta56_u_mem {e : PowerSeries ℤ} (he : e * etaB = etaA)
    (ha : ((fun z => theta24A (Periodic.qParam 1 z)), PowerSeries.map (Int.castRingHom ℂ) etaA) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (hb : ((fun z => theta24B (Periodic.qParam 1 z)), PowerSeries.map (Int.castRingHom ℂ) etaB) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    ((fun z => Periodic.qParam 1 z * sunU z), PowerSeries.map (Int.castRingHom ℂ) e) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  classical
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  have hn (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _
  let b := fun z : ℂ => if theta24B (q z) = 0 then (1 : ℂ) else theta24B (q z)
  have hbn (z : ℂ) : b z ≠ 0 := by
    unfold b
    split
    · exact one_ne_zero
    · assumption
  have hbe : b =ᶠ[l] (fun z => theta24B (q z)) := by
    filter_upwards [(tendsto_comap : Tendsto Complex.im l atTop).eventually
      (eventually_gt_atTop 0)] with z hz
    have hu := (sunU_regular z hz).1
    rw [theta24U_expr] at hu
    have h : theta24B (q z) ≠ 0 := by
      intro h
      change theta24A (q z) / (q z * theta24B (q z)) ≠ 0 at hu
      simp [h] at hu
    exact if_neg h
  obtain ⟨u,hu⟩ := (show IsUnit etaB from
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [etaB_const]))
  let v := (↑(u⁻¹) : PowerSeries ℤ)
  have hv : etaB * v = 1 := by rw [← hu]; exact u.val_inv
  have hev : etaA * v = e := by rw [← he, mul_assoc, hv, mul_one]
  have hi : ((fun z => (b z)⁻¹), PowerSeries.map (Int.castRingHom ℂ) v) ∈
      ParamGerm.ring l q := by
    apply inverse_mem (curve50_eventual hn hbe hb)
    apply Prod.ext
    · funext z
      exact mul_inv_cancel₀ (hbn z)
    · change PowerSeries.map (Int.castRingHom ℂ) etaB * PowerSeries.map (Int.castRingHom ℂ) v = 1
      rw [← map_mul, hv, map_one]
  have hm := (ParamGerm.ring l q).mul_mem ha hi
  change ((fun z => theta24A (q z) * (b z)⁻¹),
    PowerSeries.map (Int.castRingHom ℂ) etaA * PowerSeries.map (Int.castRingHom ℂ) v) ∈
    ParamGerm.ring l q at hm
  rw [← map_mul, hev] at hm
  refine curve50_eventual hn ?_ hm
  filter_upwards [hbe] with z hz
  change q z * sunU z = theta24A (q z) * (b z)⁻¹
  rw [theta24U_expr, hz]
  change q z * (theta24A (q z) / (q z * theta24B (q z))) = _
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (q z * (q z)⁻¹) * (theta24A (q z) * (theta24B (q z))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hn z), one_mul]

end Q494.Modular
