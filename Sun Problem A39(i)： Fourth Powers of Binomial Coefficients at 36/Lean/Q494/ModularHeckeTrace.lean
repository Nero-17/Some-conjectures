import Q494.ModularTraceMap
import Q494.DigitTraceSplit
import Q494.ModularRegular

namespace Q494.Modular

set_option maxHeartbeats 1000000 in
theorem hecke_cusp_trace {D S : Type*} [CommRing D] [CommRing S]
    {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}
    (r u v t : PowerSeries ℤ) (A : ℕ → ℂ) (hz : IsPrimitiveRoot ζ p)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)
    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom hp.out.pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom hp.out.pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom hp.out.pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom hp.out.pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val))
    (htr : T^(p-1) * (∑ i, roots i) = ∑ n ∈ Finset.range p, c (A n) * T^n) :
    (∑ i ∈ Finset.range p,
      PowerSeries.C (A i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (t^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * PowerSeries.X^p * u * traceExtract p r)) := by
  let f := traceAtPowerHom hp.out.pos
  have hb : (∑ i ∈ Finset.range p, regularRotation p ζ r i) =
      (p : PowerSeries ℂ) * f PowerSeries.X * f (traceExtract p r) := by
    rw [regularRotation_sum hp.out.one_lt hz r]
    unfold f
    rw [traceAtPowerHom_X, traceAtPowerHom_apply]
  have he := mapped_trace (p := p) G (fun i => F (roots i)) (regularRotation p ζ r)
    (f PowerSeries.X) (f u) (f v) (f (traceExtract p r)) (f t)
    (by simpa only [map_pow, map_mul, f] using hinf)
    (by intro i; simpa only [map_mul, map_pow, map_natCast, f] using hfin i) hb
  have hconst (x : ℂ) : cuspSubst (PowerSeries.X^p) h0 (PowerSeries.C x) = PowerSeries.C x := by
    exact (PowerSeries.substAlgHom (R := ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero h0)).commutes x
  have heq : cuspSubst (PowerSeries.X^p) h0
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t) = f (PowerSeries.X*t) := by
    rw [show f (PowerSeries.X*t) = cuspSubst (PowerSeries.X^p) h0
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*t)) by rfl,
      map_mul (PowerSeries.map _), PowerSeries.map_X]
  apply subst_power_injective hp.out.pos h0
  apply hg
  change G (cuspSubst (PowerSeries.X^p) h0 _) =
    G (f (t^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * PowerSeries.X^p * u * traceExtract p r)))
  calc
    _ = F (∑ n ∈ Finset.range p, c (A n) * T^n) := by
      rw [map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hconst, map_pow, heq, map_mul, map_pow, map_mul F, map_pow F, hc, hT]
    _ = _ := by
      rw [← htr, map_mul F, map_pow F, map_sum, hT]
      simpa only [map_mul, map_pow, map_natCast, map_add, f] using he

end Q494.Modular
