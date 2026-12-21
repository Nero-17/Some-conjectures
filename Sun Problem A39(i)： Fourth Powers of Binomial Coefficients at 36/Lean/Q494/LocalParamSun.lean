import Q494.SunHecke
import Q494.LocalParamHecke

namespace Q494.Modular
open Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem prime_from_hecke_regular {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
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
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    (hlow : ∀ j < p, ∀ k, f k^(p-1)*(∏ i, (X - C (g i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * (f k)^i)
    (j : ι) (hevt : f j = (36 : ℂ)⁻¹)
    (hevr : ∀ i, g i j = traceRoot p H (hecke p i) (cmRadical/10)) :
    (∃ T a, SplitHeckeInput p T a) ∧ DoubleW p ∧ WeightedJet p := by
  obtain ⟨T,roots,hT,hi,hf,htr',hlow',heT,her⟩ :=
    hecke_functions_of_regular hq hn N a ζ r u v t A f g htreg hinf hfin htr hlow
  exact prime_from_hecke_functions h H hh hs N a hz r u v t ht A huZ hvZ s hsZ hcZ hparamZ
    hphi hw P hrot (scalar hq) T roots (F hq) G injective_G (F_scalar hq) hT hi hf htr'
    hlow' (ev hq hn j) (ev_scalar hq hn j) ((heT j).trans hevt) (fun i => (her i j).trans (hevr i))

end Q494.Modular
