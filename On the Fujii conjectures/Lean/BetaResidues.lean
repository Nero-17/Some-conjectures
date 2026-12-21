import PrimeMellin
import Mathlib.Analysis.Analytic.Order

open Set Filter
open scoped Topology
namespace FujiiPaper
noncomputable section

def dirichletBeta : ℂ → ℂ := ZMod.LFunction (fun k : ZMod 4 => (ZMod.χ₄ k : ℂ))

theorem dirichletBeta_entire (z : ℂ) : AnalyticAt ℂ dirichletBeta z := by
  have h : ∑ k : ZMod 4, (ZMod.χ₄ k : ℂ) = 0 := by
    exact_mod_cast (by decide : ∑ k : ZMod 4, ZMod.χ₄ k = 0)
  exact (ZMod.differentiable_LFunction_of_sum_zero h).analyticAt z

theorem dirichletBeta_order_finite (ρ : ℂ) : (analyticOrderAt dirichletBeta ρ) ≠ ⊤ := by
  have h₂ : dirichletBeta 2 ≠ 0 := by
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    rw [dirichletBeta, ZMod.LFunction_eq_LSeries _ (by norm_num : 1 < (2:ℂ).re)]
    exact χ.LSeries_ne_zero_of_one_lt_re (by norm_num)
  by_contra ht
  have hzero : dirichletBeta = (0 : ℂ → ℂ) := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => dirichletBeta_entire z) (fun _ _ => analyticAt_const)
    (analyticOrderAt_eq_top.mp ht)
  exact h₂ (congrFun hzero 2)

def betaMultiplicity (ρ : ℂ) : ℕ := (analyticOrderAt dirichletBeta ρ).toNat

theorem betaMultiplicity_pos_iff (ρ : ℂ) : 0 < betaMultiplicity ρ ↔ dirichletBeta ρ = 0 := by
  have hc : ((betaMultiplicity ρ : ℕ) : ℕ∞) = (analyticOrderAt dirichletBeta ρ) :=
    ENat.coe_toNat (dirichletBeta_order_finite ρ)
  have hz : betaMultiplicity ρ = 0 ↔ dirichletBeta ρ ≠ 0 := by
    rw [← (dirichletBeta_entire ρ).analyticOrderAt_eq_zero, ← hc]
    simp
  simpa [Nat.pos_iff_ne_zero] using not_congr hz

/-- The logarithmic derivative at a zero has coefficient equal to its true
multiplicity and an analytic remainder, including at multiple zeros. -/
theorem beta_log_derivative_principal_part (ρ : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ z in 𝓝[≠] ρ,
      deriv dirichletBeta z / dirichletBeta z = (betaMultiplicity ρ : ℂ)/(z-ρ) + h z := by
  obtain ⟨g, hg, hg₀, he⟩ := (dirichletBeta_entire ρ).analyticOrderAt_ne_top.mp (dirichletBeta_order_finite ρ)
  have he' : dirichletBeta =ᶠ[𝓝 ρ] fun z => (z-ρ)^(betaMultiplicity ρ) * g z := he
  refine ⟨fun z => deriv g z / g z, hg.deriv.div hg hg₀, ?_⟩
  filter_upwards [he'.filter_mono nhdsWithin_le_nhds, he'.deriv.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hd hgn hga hne
  have hz₀ : z-ρ ≠ 0 := sub_ne_zero.mpr hne
  have hp := ((hasDerivAt_id z).sub_const ρ).pow (betaMultiplicity ρ)
  have hprod := (hp.mul hga.differentiableAt.hasDerivAt).deriv
  simp only [id_eq] at hprod
  change deriv (fun z => (z-ρ)^(betaMultiplicity ρ)*g z) z = _ at hprod
  simp only [Pi.mul_apply, Pi.pow_apply] at hprod
  rw [hz, hd, hprod]
  rcases hm : betaMultiplicity ρ with _ | m
  · simp
  · simp only [Nat.succ_sub_one, id_eq, mul_one, Nat.cast_succ, pow_succ]
    field_simp
    <;> ring

/-- Moving the zero to rho-u translates the principal part without altering
its order. The minus sign is the one in the prime-power Mellin transform. -/
theorem shifted_beta_pole_limit (ρ u : ℂ) :
    Tendsto (fun z : ℂ => (z-(ρ-u)) * (-deriv dirichletBeta (z+u) / dirichletBeta (z+u)))
      (𝓝[≠] (ρ-u)) (𝓝 (-(betaMultiplicity ρ : ℂ))) := by
  obtain ⟨g, hg, he⟩ := beta_log_derivative_principal_part ρ
  have hshift : Tendsto (fun z : ℂ => z+u) (𝓝[≠] (ρ-u)) (𝓝[≠] ρ) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun z : ℂ => z+u) (ρ-u) := by fun_prop
      simpa using hc.continuousWithinAt.tendsto (s := ({ρ-u}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z+u ≠ ρ
      exact fun h => hz ((eq_sub_iff_add_eq).2 h)
  have hzero : Tendsto (fun z : ℂ => z-(ρ-u)) (𝓝[≠] (ρ-u)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => z-(ρ-u)) (ρ-u) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto (s := ({ρ-u}ᶜ))
  have hv := hzero.mul (hg.continuousAt.tendsto.comp
    (hshift.mono_right nhdsWithin_le_nhds))
  have ht : Tendsto (fun z : ℂ => -(betaMultiplicity ρ : ℂ) - (z-(ρ-u))*g (z+u))
      (𝓝[≠] (ρ-u)) (𝓝 (-(betaMultiplicity ρ : ℂ))) := by
    simpa using (tendsto_const_nhds (x := -(betaMultiplicity ρ : ℂ))).sub hv
  apply ht.congr'
  filter_upwards [hshift.eventually he, self_mem_nhdsWithin] with z hz hn
  rw [neg_div, hz, show z+u-ρ = z-(ρ-u) by ring]
  field_simp [sub_ne_zero.mpr (show z ≠ ρ-u from hn)]
  <;> ring

/-- Coefficient of the pole of the full shifted Mellin integrand, including
the scale and the Gamma weight. The ordinate condition excludes Gamma poles. -/
theorem beta_weighted_pole_limit {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (u : ℝ)
    {ρ : ℂ} (him : ρ.im ≠ 0) :
    Tendsto (fun z : ℂ => (z-(ρ-u)) * ((X:ℂ)^z * (Complex.Gamma (z/a)/a) *
      (-deriv dirichletBeta (z+u) / dirichletBeta (z+u)))) (𝓝[≠] (ρ-u))
      (𝓝 (-(betaMultiplicity ρ : ℂ) * (X:ℂ)^(ρ-u) * (Complex.Gamma ((ρ-u)/a)/a))) := by
  have hgamma : ∀ j : ℕ, (ρ-(u:ℂ))/(a:ℂ) ≠ -(j:ℂ) := by
    intro j hj
    have he := congrArg Complex.im hj
    simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.neg_im, Complex.natCast_im, neg_zero] at he
    exact (div_ne_zero him ha.ne') he
  have hxcont : ContinuousAt (fun z : ℂ => (X:ℂ)^z) (ρ-u) := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
    fun_prop
  have hc : ContinuousAt (fun z : ℂ => (X:ℂ)^z * (Complex.Gamma (z/a)/a)) (ρ-u) :=
    hxcont.mul
      (((Complex.differentiableAt_Gamma _ hgamma).continuousAt.comp
        (f := fun z : ℂ => z/a) (continuousAt_id.div_const _)).div_const _)
  have h := (shifted_beta_pole_limit ρ (u:ℂ)).mul (hc.continuousWithinAt.tendsto (s := ({ρ-u}ᶜ)))
  convert h using 1
  · funext z; ring
  · congr 1; ring

/-- The pole from the smoothing kernel at zero contributes the unshifted
logarithmic derivative evaluated at u whenever beta(u) is nonzero. -/
theorem beta_weighted_origin_limit {a X : ℝ} (ha : 0 < a) (hX : 0 < X)
    {u : ℂ} (hu : dirichletBeta u ≠ 0) :
    Tendsto (fun z : ℂ => z * ((X:ℂ)^z * (Complex.Gamma (z/a)/a) *
      (-deriv dirichletBeta (z+u) / dirichletBeta (z+u)))) (𝓝[≠] 0)
      (𝓝 (-deriv dirichletBeta u / dirichletBeta u)) := by
  have hβ := dirichletBeta_entire u
  have hlog : ContinuousAt (fun z => -deriv dirichletBeta (z+u) / dirichletBeta (z+u)) 0 := by
    have h : ContinuousAt (fun z : ℂ => -deriv dirichletBeta z / dirichletBeta z) (0+u) := by
      simpa using (hβ.deriv.continuousAt.neg.div hβ.continuousAt hu)
    exact ContinuousAt.comp (f := fun z : ℂ => z+u) h (by fun_prop)
  have hg : ContinuousAt (fun z : ℂ => Complex.Gamma (z/a+1)) 0 := by
    apply ContinuousAt.comp (f := fun z : ℂ => z/a+1) _ (by fun_prop)
    simpa using (Complex.differentiableAt_Gamma 1 (fun j => by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) j])).continuousAt
  have hx : ContinuousAt (fun z : ℂ => (X:ℂ)^z) 0 := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
    fun_prop
  have h := ((hx.mul hg).mul hlog).continuousWithinAt.tendsto (s := ({0}ᶜ))
  simp only [Pi.mul_apply, Complex.cpow_zero, zero_div, zero_add, Complex.Gamma_one, one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z/(a:ℂ) ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.mpr ha.ne')
  simp only [Pi.mul_apply]
  rw [Complex.Gamma_add_one _ hz']
  ring

end
end FujiiPaper
