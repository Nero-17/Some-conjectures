import Q494.SunOrderFinite
import Q494.SunOrderDeriv
import Q494.SunOrderBranch

namespace Q494.Modular
open Q494.Eta Filter
open scoped Topology

theorem sunTheta_analytic {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (sunTheta sunU) z := by
  have h := sunU_analytic hz
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact (h.deriv.div h (sunU_regular z hz).1).neg.div analyticAt_const hc

noncomputable def sunFactor (z : ℂ) :=
  -(2 * (Real.pi : ℂ) * Complex.I) * (sunU z - 25 / sunU z)

theorem sun_factor_ne {z : ℂ} (hz : 0 < z.im)
    (hp : actualX z ≠ 16) (hm : actualX z ≠ -4) : sunFactor z ≠ 0 := by
  have hu := (sunU_regular z hz).1
  have h : (sunU z - 25 / sunU z)^2 = (actualX z - 16)*(actualX z + 4) := by
    change _ = (sunU z + 6 + 25 / sunU z - 16)*(sunU z + 6 + 25 / sunU z + 4)
    field_simp
    ring
  refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)) ?_
  intro e
  rw [e, zero_pow (by decide : 2 ≠ 0)] at h
  exact mul_ne_zero (sub_ne_zero.mpr hp) (by intro g; apply hm; linear_combination g) h.symm

theorem sun_deriv_eq {z : ℂ} (hz : 0 < z.im) :
    deriv actualX z = sunFactor z * sunTheta sunU z := by
  obtain ⟨hn,hu⟩ := sunU_regular z hz
  have h := (hu.hasDerivAt.add_const 6).add ((hasDerivAt_const z (25 : ℂ)).div hu.hasDerivAt hn)
  change deriv (fun w => sunU w + 6 + 25 / sunU w) z = _
  refine h.deriv.trans ?_
  unfold sunFactor sunTheta
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [Complex.I_ne_zero]
  <;> ring

theorem sun_order_zero_aux {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0)
    (D : ℂ → ℂ) (hd : AnalyticAt ℂ D z) (hn : D z ≠ 0)
    (hid : ∀ w : ℂ, 0 < w.im → sunTheta sunU w ^ 24 = actualX w ^ 18 * D w) :
    analyticOrderAt actualX z = 4 ∧ analyticOrderAt (sunTheta sunU) z = 3 := by
  have ha := actualX_analytic hz
  have ht := sunTheta_analytic hz
  have hu := sunU_analytic hz
  have hf : AnalyticAt ℂ sunFactor z := analyticAt_const.mul
    (hu.sub (analyticAt_const.div hu (sunU_regular z hz).1))
  have hfn := sun_factor_ne hz (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  have hh : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  have eq : analyticOrderAt (deriv actualX) z =
      analyticOrderAt (sunFactor * sunTheta sunU) z :=
    analyticOrderAt_congr (hh.mono fun _ hw => sun_deriv_eq hw)
  rw [analyticOrderAt_mul hf ht, hf.analyticOrderAt_eq_zero.mpr hfn, zero_add] at eq
  have fin := actualX_order_ne_top hz
  have h1 := sun_order_deriv ha hx fin
  rw [eq] at h1
  have h2 : analyticOrderAt (sunTheta sunU ^ 24) z = analyticOrderAt (actualX ^ 18 * D) z :=
    analyticOrderAt_congr (hh.mono fun w hw => hid w hw)
  rw [analyticOrderAt_mul (ha.pow 18) hd, hd.analyticOrderAt_eq_zero.mpr hn, add_zero,
    analyticOrderAt_pow ht, analyticOrderAt_pow ha] at h2
  have ft : analyticOrderAt (sunTheta sunU) z ≠ ⊤ := by
    intro e
    apply fin
    rw [h1, e, top_add]
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ft
  rw [h1, ← hm] at h2 ⊢
  have h3 : 24 * m = 18 * (m+1) := by
    simp only [nsmul_eq_mul] at h2
    exact_mod_cast h2
  have : m = 3 := by omega
  subst m
  norm_num

end Q494.Modular
