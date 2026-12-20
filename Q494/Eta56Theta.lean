import Q494.Curve50Germ

namespace Q494.Modular
open Filter Topology Function Q494.ParamGerm PowerSeries
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem eta56_theta_of_deriv {e w : PowerSeries ℤ} (hw : e*w = 1)
    (hu : ((fun z => Periodic.qParam 1 z * sunU z), PowerSeries.map (Int.castRingHom ℂ) e) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (hd : ((fun z => Periodic.qParam 1 z * deriv sunU z / (2*Real.pi*Complex.I)),
      PowerSeries.map (Int.castRingHom ℂ) (digitTheta e - e)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (1 - digitTheta e*w)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  let m := PowerSeries.map (Int.castRingHom ℂ)
  have hn (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _
  have hp : ∀ᶠ z in l, 0 < z.im :=
    (tendsto_comap : Tendsto Complex.im l atTop).eventually (eventually_gt_atTop 0)
  let u := fun z : ℂ => if 0 < z.im then q z * sunU z else 1
  have hmem : (u,m e) ∈ ParamGerm.ring l q :=
    curve50_eventual hn (hp.mono fun z hz => if_pos hz) hu
  let a : ParamGerm.ring l q := ⟨(u,m e),hmem⟩
  have ha (z : ℂ) : eval l q z a ≠ 0 := by
    change u z ≠ 0
    unfold u
    split
    · exact mul_ne_zero (hn z) (sunU_regular z (by assumption)).1
    · exact one_ne_zero
  have hi : expansion l q a * m w = 1 := by
    change m e * m w = 1
    rw [← map_mul, hw, map_one]
  have hi' := inverse_regular a ha _ hi
  have h := (ParamGerm.ring l q).neg_mem ((ParamGerm.ring l q).mul_mem hd hi')
  change ((fun z => -(q z * deriv sunU z / (2*Real.pi*Complex.I) * (u z)⁻¹)),
    -(m (digitTheta e - e) * m w)) ∈ ParamGerm.ring l q at h
  rw [← map_mul, ← map_neg, sub_mul, hw, neg_sub] at h
  refine curve50_eventual hn ?_ h
  filter_upwards [hp] with z hz
  change -(deriv sunU z / sunU z) / (2*Real.pi*Complex.I) =
    -(q z * deriv sunU z / (2*Real.pi*Complex.I) * (u z)⁻¹)
  unfold u
  rw [if_pos hz, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = -(q z * (q z)⁻¹) * (deriv sunU z * (sunU z)⁻¹) *
        (2*Real.pi*Complex.I)⁻¹ := by rw [mul_inv_cancel₀ (hn z)]; ring
    _ = _ := by ring

end Q494.Modular
