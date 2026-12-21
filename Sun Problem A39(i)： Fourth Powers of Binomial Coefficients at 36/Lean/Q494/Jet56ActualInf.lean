import Q494.Jet50Infinity
import Q494.ModularQParam

namespace Q494.Modular
open Filter Topology Function UpperHalfPlane Q494.Eta Q494.ParamGerm
set_option maxHeartbeats 3200000

theorem jet56_H_div (B t : PowerSeries ℤ)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1)) :
    ((fun w : ℂ => sunH sunU w / Periodic.qParam 1 w),
      PowerSeries.map (Int.castRingHom ℂ) (t*B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1) := by
  let l := comap Complex.im (atTop : Filter ℝ)
  let q := Periodic.qParam 1
  have hq : Tendsto q l (𝓝 0) :=
    (Periodic.qParam_tendsto (zero_lt_one : (0 : ℝ) < 1)).mono_right nhdsWithin_le_nhds
  have hn : ∀ w, q w ≠ 0 := fun _ => Complex.exp_ne_zero _
  let a : ParamGerm.ring l q := ⟨_, (ParamGerm.ring l q).mul_mem ht hΘ⟩
  have hc : PowerSeries.constantCoeff (expansion l q a) = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t) *
      PowerSeries.map (Int.castRingHom ℂ) B) = 0
    simp only [map_mul, PowerSeries.map_X, PowerSeries.constantCoeff_X, zero_mul]
  obtain ⟨b,hb⟩ := divisible hq hn a hc
  suffices ((fun w : ℂ => sunH sunU w / q w),
      PowerSeries.map (Int.castRingHom ℂ) (t*B)) = b.val by
    rw [show Periodic.qParam 1 = q from rfl, this]
    exact b.property
  apply coord_cancel hn
  have he : a.val = coordinate q * b.val := congrArg Subtype.val hb
  rw [← he]
  apply Prod.ext
  · funext w
    exact mul_div_cancel₀ (sunH sunU w) (hn w)
  · change PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) (t*B) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t) * PowerSeries.map (Int.castRingHom ℂ) B
    rw [map_mul, map_mul, PowerSeries.map_X, mul_assoc]

theorem jet56_actual_inf {p : ℕ} (hp : 0 < p) (τ : ℍ → ℂ)
    (he : τ =ᶠ[atImInfty] (fun k : ℍ => (k : ℂ))) (B t v : PowerSeries ℤ)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) B) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) (t*B) = 1) :
    ((fun k => Periodic.qParam p (τ k) ^ (p*(p-1)) *
      traceRoot p (sunH sunU) (hecke p none) (τ k)),
      traceAtPowerHom hp (t*B*v)) ∈ ParamGerm.ring atImInfty
        (fun k => Periodic.qParam p (τ k)) := by
  let z := fun k => Periodic.qParam p (τ k)
  let l := comap Complex.im (atTop : Filter ℝ)
  have hτ : Tendsto τ atImInfty l := tendsto_coe_atImInfty.congr' he.symm
  have hz : Tendsto z atImInfty (𝓝 0) :=
    ((Periodic.qParam_tendsto (by exact_mod_cast hp : (0 : ℝ) < p)).comp hτ).mono_right
      nhdsWithin_le_nhds
  have hpow (k : ℍ) : Periodic.qParam 1 (τ k) = z k ^ p := by
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold z Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp
  have pull (σ : ℍ → ℂ) (hs : Tendsto σ atImInfty l) :
      ((fun k => sunH sunU (σ k) / Periodic.qParam 1 (σ k)),
        PowerSeries.map (Int.castRingHom ℂ) (t*B)) ∈
        ParamGerm.ring atImInfty (fun k => Periodic.qParam 1 (σ k)) := by
    have hq : Tendsto (fun k => Periodic.qParam 1 (σ k)) atImInfty (𝓝 0) :=
      ((Periodic.qParam_tendsto (zero_lt_one : (0 : ℝ) < 1)).comp hs).mono_right
        nhdsWithin_le_nhds
    have ha := compose_power hq σ hs 1 (by decide) (fun _ => (pow_one _).symm)
      (⟨_,jet56_H_div B t hΘ ht⟩ : ParamGerm.ring l (Periodic.qParam 1))
    rw [pow_one, ← PowerSeries.map_algebraMap_eq_subst_X] at ha
    simpa using ha
  refine jet50_infinity hp hz (fun _ => Complex.exp_ne_zero _) τ (t*B) v ?_ ?_ hvZ
  · have ha := pull τ hτ
    simp only [hpow] at ha
    exact ha
  · have hf (w : ℂ) : fracAct (hecke p none) w = (p : ℂ) * w := by
      simp [hecke, fracAct, rowValue]
    have hs : Tendsto (fun w : ℂ => fracAct (hecke p none) w) l l := by
      apply tendsto_comap_iff.mpr
      have hi : Tendsto Complex.im l atTop := tendsto_comap
      simpa [comp_def, hf, Complex.mul_im] using
        hi.const_mul_atTop (by exact_mod_cast hp : (0 : ℝ) < p)
    have hb := pull (fun k => fracAct (hecke p none) (τ k)) (hs.comp hτ)
    have eq (k : ℍ) : Periodic.qParam 1 (fracAct (hecke p none) (τ k)) = (z k ^ p)^p := by
      rw [← hpow, hf]
      unfold Periodic.qParam
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp only [eq] at hb
    exact hb

end Q494.Modular
