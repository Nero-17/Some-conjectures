import Q494.Transfer56
import Q494.Transfer56Shape
import Q494.Transfer56Clear
import Q494.Transfer56T
import Q494.Transfer56H
import Q494.Transfer56Shift
import Q494.Transfer56Regular
import Q494.Transfer56Jet
import Q494.Trace50QSeries
import Q494.SchwarzActual

namespace Q494
open UpperHalfPlane Modular Eta Eta.XCert Filter Function.Periodic PowerSeries Topology

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000

theorem transfer56_of_poly {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA)
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 4) (h4 : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2)
    (hx : ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
      schwarzActual actualX (z : ℂ) = actualX (z : ℂ)^4 * P.eval ((actualX (z : ℂ))⁻¹)) :
    ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ) := by
  obtain ⟨R,hr,hlog⟩ := cusp_param_log_exists a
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
  refine transfer56_identify a R hr hlog H s j k (X*f a.B) P (transfer56_shape a he)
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


