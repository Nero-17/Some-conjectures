import Q494.Eta50Actual
import Q494.Transfer56Join

namespace Q494
open PowerSeries Trace50Field

set_option maxHeartbeats 2400000 in
theorem eta64_trace_both {e : PowerSeries ℤ} (a : CuspIntData e)
    (R : PowerSeries ℂ) (hr : coeff 0 R = 0)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (P : Polynomial ℂ)
    (hpoly : (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 = ι (P : PowerSeries ℂ))
    (hdeg : P.natDegree ≤ 4)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ)) ∧
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F * R) = (franelG n : ℂ)) := by
  let f := PowerSeries.map (Int.castRingHom ℂ)
  letI : CharZero L := ⟨by
    intro m n h
    have h' : ι (PowerSeries.C (m : ℂ)) = ι (PowerSeries.C (n : ℂ)) := by
      simpa only [map_natCast] using h
    have hc := congrArg (constantCoeff (R := ℂ)) (inj h')
    simpa using hc⟩
  obtain ⟨hs,hparam⟩ := cusp_complex_param ι d compat l hl a.U (subst a.Q a.B) a.F a.S R
    a.hunit a.hs a.hparam hlog
  refine (schwarz_bridge ι inj d Trace50Field.mul compat l _ hl ht (f a.F) R ?_ hr hs hparam
    (f a.Q) (f a.U) (f a.V) (f a.W) (f a.Y) ?_ ?_ ?_ hlog P hpoly hdeg he hp hm)
  · unfold f
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, a.f0, map_one]
  · simpa only [f, map_mul, PowerSeries.map_X] using congrArg f a.hq
  · simpa only [map_add, map_mul, map_ofNat, map_pow] using congrArg f a.hu
  · simpa only [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow] using congrArg f a.hv

end Q494

namespace Q494
open PowerSeries Trace50Field

set_option maxHeartbeats 1800000 in
theorem eta64_identify_both {e : PowerSeries ℤ} (a : CuspIntData e)
    (R : PowerSeries ℂ) (hr : coeff 0 R = 0)
    (hlog : schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R)
    (H Iseries J K t : PowerSeries ℂ) (P : Polynomial ℂ)
    (hH : subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) H =
      PowerSeries.map (Int.castRingHom ℂ) a.U)
    (ht : subst (PowerSeries.map (Int.castRingHom ℂ) a.Q) t = X)
    (hi : schwarzEuler H = Iseries + H)
    (hj : schwarzEuler Iseries = J + Iseries)
    (hk : schwarzEuler J = K + J)
    (h : 2 * H^2 * P.eval₂ C t * Iseries^4 =
      (H - 16*X)^2 * (H + 4*X)^2 * (3*J^2 - 2*K*Iseries))
    (hdeg : P.natDegree ≤ 4)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ)) ∧
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F * R) = (franelG n : ℂ)) := by
  refine eta64_trace_both a R hr hlog P ?_ hdeg he hp hm
  refine trace50_transfer a R H Iseries J K (P : PowerSeries ℂ) hlog hi hj hk
    ⟨hH, (trace50_pull a).2.2, ?_⟩
  let q := PowerSeries.map (Int.castRingHom ℂ) a.Q
  have hq : constantCoeff q = 0 := by
    unfold q
    rw [a.hq, map_mul, PowerSeries.map_X, map_mul, constantCoeff_X, zero_mul]
  have h' := congrArg (cuspSubst q hq) h
  have hH' := (cuspSubst_apply q hq H).trans hH
  simp only [map_mul, map_pow, map_ofNat, map_add, map_sub, hH', cuspSubst_X,
    transfer56_poly q t hq ht P] at h'
  simp only [cuspSubst_apply] at h'
  exact h'

end Q494

namespace Q494
open UpperHalfPlane Modular Eta Eta.XCert Filter Function.Periodic PowerSeries Topology

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem eta64_log {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord) :
    ∃ R : PowerSeries ℂ, coeff 0 R = 0 ∧
    schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
      PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R ∧
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ)) ∧
    (∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F * R) = (franelG n : ℂ)) := by
  obtain ⟨P,hdeg,h4,hp,hm,hx⟩ := schwarz56_final h
  obtain ⟨R,hr,hlog⟩ := cusp_param_log_exists a
  refine ⟨R,hr,hlog,?_⟩
  let q := fun z : ℍ => qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  have hn (z : ℍ) : q z ≠ 0 := Complex.exp_ne_zero _
  let f := PowerSeries.map (Int.castRingHom ℂ)
  let H := f integralX
  let s := schwarzEuler H - H
  let j := schwarzEuler s - s
  let k := schwarzEuler j - j
  have hi := jet56_shift hq hn scaledX transfer56_regular_analytic H transfer56_H_mem
  have hj := jet56_shift hq hn _ hi.2 s hi.1
  have hk := jet56_shift hq hn _ hj.2 j hj.1
  refine eta64_identify_both a R hr hlog H s j k (X*f a.B) P (transfer56_shape a he)
    (trace50_pull a).2.1 (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm
    (sub_add_cancel _ _).symm ?_ hdeg h4 hp hm
  apply ParamGerm.trace50_q_series hq hn ⟨_,transfer56_H_mem⟩ ⟨_,hi.1⟩
    ⟨_,hj.1⟩ ⟨_,hk.1⟩ ⟨_,transfer56_t_mem a he⟩ P
  filter_upwards [transfer56_regular, transfer56_jet] with z hz hd
  have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hd' : deriv actualX (z : ℂ) ≠ 0 := by
    intro hz'
    have hv := hd.1
    rw [hz', mul_zero] at hv
    exact mul_ne_zero hc hz.2.2 hv.symm
  exact transfer56_clear actualX (z : ℂ) (q z) _ _ _ _ _ _ hz.1 hz.2.1 hd' hc
    (scaledX_eq (z : ℂ) z.im_pos).symm hd.1 hd.2.1 hd.2.2 (hx z hz.1)

end Q494



namespace Q494
open PowerSeries Eta Eta.XCert

set_option maxHeartbeats 3000000 in
theorem eta64_param {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord) :
    ∃ (e : PowerSeries ℤ) (a : CuspIntData e) (R : PowerSeries ℂ),
      e * etaB = etaA ∧ a.Q = X * a.U ∧ constantCoeff a.U = 1 ∧
      coeff 0 R = 0 ∧
      schwarzEuler (PowerSeries.map (Int.castRingHom ℂ) a.U) =
        PowerSeries.map (Int.castRingHom ℂ) a.U * schwarzEuler R ∧
      PowerSeries.map (Int.castRingHom ℂ) a.F = PowerSeries.mk (fun n => (franelFourth n : ℂ)) ∧
      PowerSeries.mk (fun n => (franelG n : ℂ)) = PowerSeries.map (Int.castRingHom ℂ) a.F * R := by
  obtain ⟨e,he,⟨a⟩⟩ := eta50_actual
  obtain ⟨R,hr,hlog,hF,hG⟩ := eta64_log a he h
  refine ⟨e,a,R,he,a.hq,?_,hr,hlog,?_,?_⟩
  · rw [a.hu, a.hv]
    simp [a.q0]
  · ext n
    rw [coeff_mk, hF]
  · ext n
    rw [coeff_mk, hG]

end Q494
