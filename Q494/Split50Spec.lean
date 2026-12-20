import Q494.LocalParamSun
import Q494.PhiThetaCM
import Q494.LocalParamHecke

namespace Q494.Modular
open Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem split50_sun_regular {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (prod : ∀ y : ℂ, (y-actualX (3*cmTau))*(y-actualX (cmTau/3))*
      (y-actualX ((cmTau+1)/3))*(y-actualX ((cmTau+2)/3)) =
      Newton.phi (actualX cmTau) y)
    (hs : cmSignLaw p (sunH sunU))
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
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))


    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ) (j : ι) (hj : τ j = cmRadical/10)
    (htreg : ((fun x => sunT sunU (τ x)), traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * (fun i x => traceRoot p (sunH sunU) (hecke p i) (τ x)) none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, ((fun i x => traceRoot p (sunH sunU) (hecke p i) (τ x)) (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, (fun x => sunT sunU (τ x)) j^(p-1)*(∑ i, (fun i x => traceRoot p (sunH sunU) (hecke p i) (τ x)) i j) = ∑ n ∈ Finset.range p, A n*((fun x => sunT sunU (τ x)) j)^n)
    (hlow : ∀ j < p, ∀ k, (fun x => sunT sunU (τ x)) k^(p-1)*(∏ i, (X - C ((fun i x => traceRoot p (sunH sunU) (hecke p i) (τ x)) i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * ((fun x => sunT sunU (τ x)) k)^i)
    : (∃ T a, SplitHeckeInput p T a) ∧ DoubleW p ∧ WeightedJet p := by
  obtain ⟨htcm, hh⟩ := sun_cm_values_of_equation prod
  refine prime_from_hecke_regular h (sunH sunU) hh hs N a hz r u v t ht A huZ hvZ s hsZ hcZ
    hparamZ hphi hw P hrot hq hn (fun x => sunT sunU (τ x))
    (fun i x => traceRoot p (sunH sunU) (hecke p i) (τ x)) htreg hinf hfin htr hlow j ?_ ?_
  · change sunT sunU (τ j) = _
    rw [hj, htcm]
  · intro i
    change traceRoot p (sunH sunU) (hecke p i) (τ j) = _
    rw [hj]

end Q494.Modular
