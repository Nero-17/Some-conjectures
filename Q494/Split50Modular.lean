import Q494.Split50Principal
import Q494.SunInvH
import Q494.SunOnto
import Q494.ModularSunHolo
namespace Q494.Modular
open UpperHalfPlane Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem split50_modular {p : ℕ} [Fact p.Prime] (h : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (hti : t * XCert.integralX = 1)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (hf : ∀ k, f k = sunT sunU (τ k))
    (hg : ∀ i k, g i k = traceRoot p (sunH sunU) (hecke p i) (τ k))
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (hup : ∀ k, 0 < (τ k).im) (hnx : ∀ k, actualX (τ k) ≠ 0)
    (j : ι) (hj : τ j = cmRadical/10) :
    (∃ T a, SplitHeckeInput p T a) ∧ DoubleW p ∧ WeightedJet p := by
  have hp := (Fact.out : p.Prime)
  have hn10 : ¬ (p : ℤ) ∣ 10 := by
    intro hd
    have hd' : p ∣ 10 := by exact_mod_cast hd
    have he := Nat.le_of_dvd (by decide : 0 < 10) hd'
    have hne : p ≠ 10 := by
      intro e
      rw [e] at hp
      norm_num at hp
    have hh : p = 8 ∨ p = 9 := by omega
    rcases hh with e | e <;> rw [e] at hd' <;> norm_num at hd'
  have hz0 : ∀ w : ℂ, 0 < w.im → actualX w = 0 → sunTheta sunU w = 0 := by
    intro w hw hx
    by_contra hn
    have ho := (sunTheta_reg w hw).analyticOrderAt_eq_zero.mpr hn
    rw [(sun_order_zero hrw hw hx).2] at ho
    norm_num at ho
  have hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z := by
    intro i w hw
    have hd : 0 < (hecke p i).det := by
      cases i <;> simp [hecke,Matrix.det_fin_two,hp.pos]
    simpa only [one_div] using sun_slash_inv_analytic hrw (hecke p i) w hd hw
  obtain ⟨w,hw',hw0⟩ := sun_onto hrw 0
  exact split50_principal h hrw hn10 hz0 hi (sun_product_holo p hz0 hi)
    ⟨⟨w,hw'⟩, hw0⟩ hz r u v t ht hti huZ hvZ s hsZ hcZ hparamZ hw hq hn τ f g hf hg
    htreg hinf hfin hup hnx j hj

end Q494.Modular
