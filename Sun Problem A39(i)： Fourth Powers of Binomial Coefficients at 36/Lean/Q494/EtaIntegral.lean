import Mathlib

namespace Q494.Eta.XCert

noncomputable section
open PowerSeries

def finiteEuler (m n : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range n, (1 - X ^ (m * (i + 1)))

theorem coeff_finiteEuler_succ (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) :
    coeff k (finiteEuler m (n + 1)) = coeff k (finiteEuler m n) := by
  have hd : k < m * (n + 1) := by
    calc
      k < 1 * (n + 1) := by omega
      _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hm
  have hv : (X : PowerSeries ℤ) ^ (m * (n + 1)) ∣
      finiteEuler m n * X ^ (m * (n + 1)) := dvd_mul_left _ _
  have hz := (PowerSeries.X_pow_dvd_iff.mp hv) k hd
  have he : finiteEuler m (n + 1) =
      finiteEuler m n - finiteEuler m n * X ^ (m * (n + 1)) := by
    rw [finiteEuler, Finset.prod_range_succ, mul_sub, mul_one, finiteEuler]
  rw [he, map_sub, hz, sub_zero]

def formalEuler (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff k (finiteEuler m k)

theorem coeff_formalEuler (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) :
    coeff k (formalEuler m) = coeff k (finiteEuler m n) := by
  induction n, hk using Nat.le_induction with
  | base => simp [formalEuler]
  | succ n hn ih => rw [coeff_finiteEuler_succ m n k hm hn, ih]

theorem constantCoeff_formalEuler (m : ℕ) :
    constantCoeff (formalEuler m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalEuler, PowerSeries.coeff_mk]
  simp [finiteEuler]

end
end Q494.Eta.XCert
