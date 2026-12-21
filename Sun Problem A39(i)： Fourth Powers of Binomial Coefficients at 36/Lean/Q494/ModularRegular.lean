import Q494.ModularFilter
import Q494.ModularPole

namespace Q494.Modular

open PowerSeries Finset

/-- At z^p=q, each rotated value of z^p/H(z) is regular. -/
noncomputable def regularRotation (p : ℕ) (ζ : ℂ) (a : PowerSeries ℤ) (j : ℕ) :
    PowerSeries ℂ :=
  X^(p-1) * (C ((ζ^j)⁻¹) + X * PowerSeries.mk
    (fun n => ((coeff n a : ℤ) : ℂ) * (ζ^j)^n))

theorem regularRotation_sum {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ) :
    (∑ j ∈ range p, regularRotation p ζ a j) =
      (p : PowerSeries ℂ) * X^p * traceAtPower p (traceExtract p a) := by
  unfold regularRotation
  rw [← mul_sum, traceRotation hp hz, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [Algebra.smul_def, map_natCast]
  ring

theorem regularRotation_witness {p : ℕ} {ζ : ℂ} (hp : 1 < p)
    (hz : IsPrimitiveRoot ζ p) (a : PowerSeries ℤ)
    (f : PowerSeries ℤ →+* PowerSeries ℂ)
    (hX : f X = X^p)
    (hw : f (traceExtract p a) = traceAtPower p (traceExtract p a)) :
    f ((p : PowerSeries ℤ) * X * traceExtract p a) =
      ∑ j ∈ range p, regularRotation p ζ a j := by
  rw [regularRotation_sum hp hz, map_mul, map_mul, map_natCast, hw, hX]

end Q494.Modular



