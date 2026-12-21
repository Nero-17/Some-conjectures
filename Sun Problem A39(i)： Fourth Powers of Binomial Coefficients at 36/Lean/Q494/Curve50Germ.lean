import Q494.Curve50Eta
import Q494.EtaCMJoin
import Q494.EtaCMJoin
import Q494.LocalParamActual
import Q494.Inert50Germ

namespace Q494.Modular
open Filter Topology Function Q494.Eta.XCert Q494.ParamGerm PowerSeries
open Q494.Eta (actualX)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem curve50_eventual {l : Filter ℂ} {z f g : ℂ → ℂ} {S : PowerSeries ℂ}
    (hz : ∀ i, z i ≠ 0) (he : f =ᶠ[l] g) (hg : (g,S) ∈ ParamGerm.ring l z) :
    (f,S) ∈ ParamGerm.ring l z := by
  have hd := mem_of_eventually_zero (l := l) (f-g)
    (he.mono fun i hi => sub_eq_zero.mpr hi) hz
  have ha := (ParamGerm.ring l z).add_mem hd hg
  change (f-g+g, 0 + S) ∈ ParamGerm.ring l z at ha
  rw [sub_add_cancel, zero_add] at ha
  exact ha

theorem curve50_t_mem {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA) :
    (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*a.B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  have hn (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _
  have hq : Tendsto q l (𝓝 0) := by
    have hh := inert_q_tendsto.pow 31
    rw [zero_pow (by decide : (31 : ℕ) ≠ 0)] at hh
    exact hh.congr' (Eventually.of_forall fun z => (inertQ_pow31 z).symm)
  have hl : ∀ᶠ z in l, 0 < z.im ∧ actualX z ≠ 0 := by
    filter_upwards [(tendsto_comap : Tendsto Complex.im l atTop).eventually
      (eventually_gt_atTop 0), (sunX_limit (fun z : ℂ => z) hq).eventually_ne
      one_ne_zero] with z hz hx
    exact ⟨hz,right_ne_zero_of_mul hx⟩
  haveI : l.NeBot := (UpperHalfPlane.tendsto_coe_atImInfty :
    Tendsto (fun z : UpperHalfPlane => (z : ℂ)) UpperHalfPlane.atImInfty l).neBot
  obtain ⟨z₀,h₀⟩ := hl.exists
  let τ := fun z : ℂ => if 0 < z.im ∧ actualX z ≠ 0 then z else z₀
  have hτ (z : ℂ) : 0 < (τ z).im ∧ actualX (τ z) ≠ 0 := by
    unfold τ
    split
    · assumption
    · exact h₀
  have ht : τ =ᶠ[l] id := hl.mono fun z hz => if_pos hz
  have hqt : Tendsto (fun z => q (τ z)) l (𝓝 0) :=
    hq.congr' (ht.mono fun z hz => congrArg q hz.symm)
  let m := PowerSeries.map (Int.castRingHom ℂ)
  let D : ParamGerm.ring l (fun z => q (τ z)) :=
    ⟨(fun z => q (τ z) * actualX (τ z), m integralX),
      integralX_mem hqt (fun i => hn _) τ (fun _ => rfl)
        (fun i => (sunU_regular _ (hτ i).1).1)⟩
  have hi : expansion l _ D * m a.B = 1 := by
    change m integralX * m a.B = 1
    rw [← map_mul, mul_comm, curve50_eta_inverse a he, map_one]
  have hi' := inverse_regular D (fun i => mul_ne_zero (hn _) (hτ i).2) _ hi
  let r := fun z => q (τ z) / q z
  have hr : (r,(1 : PowerSeries ℂ)) ∈ ParamGerm.ring l q := by
    refine curve50_eventual (g := 1) hn ?_ (ParamGerm.ring l q).one_mem
    filter_upwards [ht] with z hz
    change q (τ z) / q z = 1
    rw [hz, id_eq, div_self (hn z)]
  let b : ParamGerm.ring l q := ⟨_,hr⟩
  let d : ParamGerm.ring l (fun z => q (τ z)) := ⟨_,hi'⟩
  have hd := ParamGerm.compose hq id tendsto_id b (fun i => show q (τ i) = q i * r i by
    unfold r
    rw [mul_comm, div_mul_cancel₀ _ (hn i)]) d
  change ((fun i => (q (τ i) * actualX (τ i))⁻¹),
    subst (X * 1) (m a.B)) ∈ ParamGerm.ring l q at hd
  have hs (Y : PowerSeries ℂ) : subst X Y = Y := by
    rw [← map_algebraMap_eq_subst_X]
    ext n
    simp
  rw [mul_one, hs] at hd
  have hu := (ParamGerm.ring l q).mul_mem (parameter hq).property hd
  rw [map_mul, PowerSeries.map_X]
  refine curve50_eventual (g := fun i => q i * (q (τ i) * actualX (τ i))⁻¹) hn ?_ hu
  filter_upwards [ht] with z hz
  change 1 / actualX z = q z * (q (τ z) * actualX (τ z))⁻¹
  rw [hz, id_eq, one_div, mul_inv_rev, mul_comm (actualX z)⁻¹,
    ← mul_assoc, mul_inv_cancel₀ (hn z), one_mul]

end Q494.Modular
