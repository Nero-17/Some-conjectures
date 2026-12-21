import Q494.LocalParamPole
import Q494.ModularHeckeTrace
import Q494.Jet50Join
import Q494.ModularHeckeFinal

noncomputable section
namespace Q494.Modular
open Polynomial Filter Topology Q494.ParamGerm
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}

theorem jet50_trace {p : ℕ} [Fact p.Prime]
    (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (A : ℕ → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (ht : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    :
    (∑ i ∈ Finset.range p,
      PowerSeries.C (A i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (t^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * PowerSeries.X^p * u * traceExtract p r)) := by
  obtain ⟨T,hT,heT⟩ := holomorphic h hn _ _ ht
  obtain ⟨b,hb,heb⟩ := pole h hn (p*(p-1)) (g none) _ hinf
  choose w hw hew using fun i => holomorphic h hn _ _ (hfin i)
  let roots : Option (ZMod p) → D h := fun i => Option.elim i b w
  have hr (i : Option (ZMod p)) (j : ι) : ev h hn j (roots i) = g i j := by
    cases i with
    | none => exact hb j
    | some i => exact hw i j
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]
  refine hecke_cusp_trace r u v t A hz h0 (scalar h) T roots (F h) G injective_G
    (F_scalar h) heT ?_ hew ?_
  · rw [map_pow (traceAtPowerHom _), traceAtPowerHom_X, ← pow_mul]
    exact heb
  · apply ext_ev h hn
    intro j
    simp only [map_mul, map_sum, map_pow, ev_scalar, hT, hr]
    exact htr j

end Q494.Modular
