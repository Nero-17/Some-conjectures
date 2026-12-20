import Q494.ModularVandermonde
import Q494.ModularRotationMatrix
import Q494.ModularRotationSeries
import Q494.ModularResidue

namespace Q494.Modular

open PowerSeries

theorem hecke_rotation_integral {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ) :
    ∃ P : Polynomial (PowerSeries ℤ),
      (∏ i ∈ Finset.range p, (1 - Polynomial.C (regularRotation p ζ a i) * Polynomial.X)) =
        P.map (traceAtPowerHom (by omega : 0 < p)) := by
  have hpos : 0 < p := by omega
  let z : Fin p → PowerSeries ℂ := fun j => C (ζ^j.val) * X
  have hpow (i : Fin p) : (z i)^p = traceAtPowerHom hpos X := by
    unfold z
    rw [mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one,
      one_pow, map_one, one_mul, traceAtPowerHom_X]
  obtain ⟨P,hP⟩ := rotationMatrix_integral hpos (traceAtPowerHom hpos) X
    (residueSeries (p := p) (rotationSeries p a)) z hpow (rotation_vandermonde_ne_zero hz)
  refine ⟨P, ?_⟩
  rw [← hP, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  unfold z
  rw [residue_rotation hpos hz, rotationSeries_eq hp hz]

end Q494.Modular
