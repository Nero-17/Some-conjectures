import Mathlib

namespace Q494.Modular

open PowerSeries

theorem rotation_vandermonde_ne_zero {p : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) :
    (Matrix.vandermonde (fun j : Fin p => C (ζ ^ j.val) * X)).det ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  apply Fin.ext
  apply hz.pow_inj i.isLt j.isLt
  have h := congrArg (fun a : PowerSeries ℂ => coeff 1 a) hij
  simpa [coeff_C_mul, coeff_X] using h

theorem rotation_vandermonde_map_ne_zero {p : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) :
    (Polynomial.C.mapMatrix
      (Matrix.vandermonde (fun j : Fin p => C (ζ ^ j.val) * X))).det ≠ 0 := by
  rw [← RingHom.map_det]
  simpa only [Polynomial.C_eq_zero, ne_eq] using
    (rotation_vandermonde_ne_zero hz)

end Q494.Modular
