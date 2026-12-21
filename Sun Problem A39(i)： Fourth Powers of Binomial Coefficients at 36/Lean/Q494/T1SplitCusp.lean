import Q494.T1SplitIntegral
import Q494.ModularLaurentFinal

namespace Q494.Modular
open Polynomial

theorem split_from_cusp_expansions {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (b : ℕ → ℤ) (hb : ∀ n < p, (b n : ZMod (p^2)) =
      franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)
    (hexp : ∀ j < p, let f := traceAtPowerHom (by omega : 0 < p)
            cuspSubst (PowerSeries.X^p) h0 (∑ i ∈ Finset.range (N j),
              PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
              (f t)^(p-1) * ((C (f (PowerSeries.X^(p-1))) -
                C (f (u*v)) * X) *
                (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
                  regularRotation p ζ r i) * X))).coeff (p+1-j))
    (he : (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ℂ) * X^p +
      ∑ i ∈ Finset.range p, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i) :
    ∃ t a, SplitHeckeInput p t a := by
  refine split_from_integral_coefficients h H hh hs b hb N a ?_ he
  intro j hj
  exact cusp_to_laurent (by omega : 1 < p) hz r u v t ht P hrot
    (p+1-j) (by omega) (N j) (a j) h0 (hexp j hj)

end Q494.Modular
