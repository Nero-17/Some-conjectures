import Q494.EtaCMClosed
import Q494.LocalParamSun
import Q494.SunLaws
import Q494.PhiThetaCM
import Q494.ModularHrot
namespace Q494.Modular
open Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem split50_actual {p : ℕ} [Fact p.Prime] (h : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hphi : ∀ x y : LaurentSeries ℂ,
      ((PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t : PowerSeries ℂ) : LaurentSeries ℂ)*x = 1 →
      ((PowerSeries.subst (PowerSeries.X^3) (PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t) :
        PowerSeries ℂ) : LaurentSeries ℂ)*y = 1 → Newton.phi x y = 0)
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
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    (hlow : ∀ j < p, ∀ k, f k^(p-1)*(∏ i, (X - C (g i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * (f k)^i)
    (j : ι) (hj : τ j = cmRadical/10) :
    (∃ T a, SplitHeckeInput p T a) ∧ DoubleW p ∧ WeightedJet p := by
  obtain ⟨he,hh⟩ := sun_cm_values_of_equation (cubic_correspondence hrw cmTau cmTau_im_pos)
  obtain ⟨P,hP⟩ := hecke_rotation_integral (by omega : 1 < p) hz r
  refine prime_from_hecke_regular h (sunH sunU) hh
    (sun_actual_cm_sign hrw (Fact.out : p.Prime).pos) N a hz r u v t ht A huZ hvZ s
    hsZ hcZ hparamZ hphi hw P hP hq hn f g htreg hinf hfin htr hlow j ?_ ?_
  · rw [hf j,hj,he]
  · intro i
    rw [hg i j,hj]

end Q494.Modular

