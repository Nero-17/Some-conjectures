import Q494.InertN
import Q494.LocalParamLimit
import Q494.T1InertGermFilter

namespace Q494.Modular
open UpperHalfPlane Filter Topology Function Q494.Eta Q494.Eta.XCert
noncomputable section

theorem inertSunN_limit (p : ℕ) :
    Tendsto (inertSunN p) (comap Complex.im atTop) (𝓝 1) := by
  have hq : Tendsto (fun z : ℂ => Periodic.qParam 1 z)
      (comap Complex.im atTop) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : (fun z : ℂ => ‖Periodic.qParam 1 z‖) =
        fun z : ℂ => Real.exp (-((2 * Real.pi) * z.im)) := by
      funext z
      unfold Periodic.qParam
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [he]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop).const_mul_atTop
        (by positivity : (0 : ℝ) < 2 * Real.pi)))
  have hx := sunX_limit (fun z : ℂ => z) hq
  have ht : Tendsto (sunT sunU) (comap Complex.im atTop) (𝓝 0) := by
    have h := hq.div hx one_ne_zero
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun z => ?_)
    change Periodic.qParam 1 z / (Periodic.qParam 1 z * actualX z) = 1 / actualX z
    simpa only [mul_one] using (mul_div_mul_left (1 : ℂ) (actualX z) (show Periodic.qParam 1 z ≠ 0 from Complex.exp_ne_zero _))
  have hc : Continuous (inertFranelValue (R := ℂ) (3*(p-1)/4+1)) := by
    unfold inertFranelValue
    fun_prop
  have h0 : inertFranelValue (3*(p-1)/4+1) (0 : ℂ) = 1 := by
    unfold inertFranelValue
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      rw [zero_pow hn, mul_zero]
    · simp
  have h := ((sunTheta_limit (fun z : ℂ => z) hq).pow (p-1)).mul
    ((hc.tendsto 0).comp ht)
  rw [one_pow, h0, one_mul] at h
  apply h.congr'
  filter_upwards [hx.eventually_ne one_ne_zero] with z hz
  exact (inertSunN_eq p (right_ne_zero_of_mul hz)).symm

theorem inertSunN_atImInfty (p : ℕ) :
    Tendsto (fun z : ℍ => inertSunN p z) atImInfty (𝓝 1) :=
  (inertSunN_limit p).comp tendsto_coe_atImInfty

end
end Q494.Modular
