import Q494.Split50Actual
import Q494.DigitTracePrincipalJoin
import Q494.LocalParamActual
import Q494.SunTraceMem
import Q494.SunReverse
namespace Q494.Modular
open UpperHalfPlane Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem split50_principal {p : ℕ} [Fact p.Prime] (h : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    (hn10 : ¬ (p : ℤ) ∣ 10)
    (hz0 : ∀ w : ℂ, 0 < w.im → actualX w = 0 → sunTheta sunU w = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (ha : ∀ j : ℕ, ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => actualX w ^ (p+1) * (sunHeckeProduct p w).coeff j) z)
    (hzX : ∃ w : ℍ, actualX (w : ℂ) = 0)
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
  obtain ⟨P,hd,he⟩ := digit_trace_principal p h
    (sun_trace_mem hrw p hn10 hz0 hi) (principal_actual_mem hrw)
  obtain ⟨w,hw0⟩ := hzX
  have h0 : P.eval 0 = 0 := by
    have e := he w
    rw [hw0, zero_mul] at e
    exact e.symm
  choose Q hdQ heQ using fun n : ℕ => digit_symm_principal p h n
    (sun_coeff_mem hrw p hn10 n (ha n)) (principal_actual_mem hrw)
  refine split50_actual h hrw (fun _ => 2*p+1) (fun n i => (Q n).coeff (2*p-i))
    hz r u v t ht (fun i => P.coeff (p-i)) huZ hvZ s hsZ hcZ hparamZ
    (XCert.actual_phi (phi_triple hrw) t hti) hw hq hn τ f g hf hg htreg hinf hfin ?_ ?_ j hj
  · intro k
    simp only [hf, hg]
    exact sun_reverse_trace (Fact.out : p.Prime).pos hd h0 (hnx k) (he ⟨τ k,hup k⟩)
  · intro n _ k
    simp only [hf, hg]
    exact sun_reverse_coeff (Fact.out : p.Prime).pos (hdQ n) (hnx k) (heQ n ⟨τ k,hup k⟩)

end Q494.Modular
