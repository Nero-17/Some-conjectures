import Q494.Inert50Local
import Q494.Inert50Assembly
import Q494.Inert50Invariant
import Q494.Inert50Unit
import Q494.Inert50Level
import Q494.Inert50Germ

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane
set_option maxHeartbeats 3200000

theorem inert50_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (B u : PowerSeries ℤ)
    (hu : PowerSeries.constantCoeff u = 1) (hb : PowerSeries.constantCoeff B = 1)
    (hF : B = PowerSeries.subst (PowerSeries.X*u) (PowerSeries.mk franelFourth))
    (htcm : sunT sunU (cmRadical/10) = (36 : ℂ)⁻¹)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    InertHeckeInput p := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨P,hP⟩ := inertSun_product h p
    (fun z hz => (sunInvH_analytic h z hz).differentiableAt)
    (inertSunClear_modular h ho) (inertSunN_limit p)
    (inert50_inv_limit (fun z : ℍ => (z : ℂ)) digit_principal_q)
  have hx : actualX (cmRadical/10) ≠ 0 := by
    intro hz
    change 1 / actualX (cmRadical/10) = (36 : ℂ)⁻¹ at htcm
    rw [hz, div_zero] at htcm
    exact (inv_ne_zero (by norm_num : (36 : ℂ) ≠ 0)) htcm.symm
  let S := {z : ℂ // 0 < z.im ∧ actualX z ≠ 0}
  let z₀ : S := ⟨cmRadical/10,cmTau_im_pos,hx⟩
  let τ : ℂ → S := fun z => if hz : 0 < z.im ∧ actualX z ≠ 0 then ⟨z,hz⟩ else z₀
  let l := comap Complex.im (atTop : Filter ℝ)
  have hq : Tendsto (fun z : ℂ => Periodic.qParam 1 z) l (𝓝 0) := by
    have he := inert_q_tendsto.pow 31
    rw [zero_pow (by decide : (31 : ℕ) ≠ 0)] at he
    exact he.congr' (Eventually.of_forall fun z => (inertQ_pow31 z).symm)
  have he : Tendsto (fun z => (τ z).val) l l := by
    apply tendsto_id.congr'
    filter_upwards [(tendsto_comap : Tendsto Complex.im l atTop).eventually
      (eventually_gt_atTop 0), (Eta.XCert.sunX_limit (fun z : ℂ => z) hq).eventually_ne
      one_ne_zero] with z hz hn
    simp only [τ, dif_pos (show 0 < z.im ∧ actualX z ≠ 0 from
      ⟨hz,right_ne_zero_of_mul hn⟩), id_eq]
  have hne : l.NeBot := by
    have hc := (tendsto_coe_atImInfty : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty l)
    exact hc.neBot
  letI : l.NeBot := hne
  refine inert50_from_germs hp hj B u hu hb hF (sunTheta sunU) (sunT sunU)
    (inertSunN p) htcm (inertSunN_eq p hx) (inertSunN_level h ho)
    (l := l) (fun z => (τ z).val) (cmRadical/10) ?_ (inert_q_tendsto.comp he)
    he (fun i => (inert_cusp_tendsto i).comp he) ?_ hΘ ht
    (inertSunN_mem p B u hΘ ht) P ?_
  · simp only [τ, dif_pos (show 0 < (cmRadical/10).im ∧ actualX (cmRadical/10) ≠ 0
      from ⟨cmTau_im_pos,hx⟩)]
  · intro z
    exact sun_theta_ne h (τ z).property.1 (τ z).property.2
  · intro z
    exact hP _ (τ z).property.1 (τ z).property.2
      (sun_theta_ne h (τ z).property.1 (τ z).property.2)

end Q494.Modular
