import Q494.Puiseux67Global
import Q494.Curve50Local

noncomputable section
namespace Q494.Puiseux67
open PowerSeries Q494.PhiEisenstein Q494.Eta Q494.Eta.XCert

variable (k : Type*) [Field k]
set_option maxHeartbeats 1800000

def etaSeries : PowerSeries k := PowerSeries.map (Int.castRingHom k) integralX

def etaLaurent : LaurentSeries k := HahnSeries.single (-1 : ℤ) 1 +
  ((PowerSeries.mk fun n => PowerSeries.coeff (n+1) (etaSeries k) : PowerSeries k) : LaurentSeries k)

theorem eta_lead : (etaLaurent k).coeff (-1) = 1 := by
  simp [etaLaurent, PowerSeries.coeff_coe]

theorem eta_below (n : ℤ) (hn : n < -1) : (etaLaurent k).coeff n = 0 := by
  simp [etaLaurent, PowerSeries.coeff_coe, show n < 0 by omega,
    show n ≠ -1 by omega, show (-1 : ℤ) ≠ n by omega]

theorem eta_shift :
    ((X : PowerSeries k) : LaurentSeries k) * etaLaurent k =
      (etaSeries k : LaurentSeries k) := by
  let H : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n+1) (etaSeries k)
  have hH : 1 + X * H = etaSeries k := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply]
      have hc : constantCoeff (etaSeries k) = 1 := by
        rw [etaSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_integralX, map_one]
      simp [hc]
    | succ n => simp [H]
  let q := algebraMap (PowerSeries k) (LaurentSeries k)
  have hX : q X = HahnSeries.single 1 1 := by
    change ((X : PowerSeries k) : LaurentSeries k) = _
    ext i
    rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
    by_cases hi : i < 0
    · rw [if_pos hi, if_neg (by omega)]
    · rw [if_neg hi, PowerSeries.coeff_X]
      split <;> split <;> first | rfl | omega
  have hi : q X * HahnSeries.single (-1) 1 = 1 := by
    rw [hX, HahnSeries.single_mul_single]
    simp
  change q X * (HahnSeries.single (-1) 1 + q H) = q (etaSeries k)
  rw [mul_add, hi, ← map_mul, ← hH, map_add, map_one]

theorem eta_phi {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord) :
    Newton.phi (etaLaurent k) (laurentExpand 3 (by decide) (etaLaurent k)) = 0 := by
  have hu : IsUnit integralX :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_integralX]; exact isUnit_one)
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hb0 := congrArg (constantCoeff (R := ℤ)) hb
  rw [map_mul, constantCoeff_integralX, one_mul, map_one] at hb0
  let B := PowerSeries.map (Int.castRingHom k) b
  let q := algebraMap (PowerSeries k) (LaurentSeries k)
  have hi : ((X*B : PowerSeries k) : LaurentSeries k) * etaLaurent k = 1 := by
    change q (X*B) * etaLaurent k = 1
    have he : q X * etaLaurent k = q (etaSeries k) := eta_shift k
    rw [map_mul, mul_comm (q X), mul_assoc, he, ← map_mul]
    unfold B etaSeries
    rw [← map_mul, mul_comm b, hb, map_one, map_one]
  refine phi_closed_cast h b hb0 (by rw [mul_comm, hb]) B rfl _ _ hi ?_
  rw [← expand_substitution 3 (by decide), ← map_mul, hi, map_one]

theorem eta_cubic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ Q : Polynomial (LaurentSeries k), Newton.phi (Polynomial.C (etaLaurent k)) Polynomial.X =
      (Polynomial.X - Polynomial.C (laurentExpand 3 (by decide) (etaLaurent k))) * Q ∧
        Q.natDegree = 3 ∧ Irreducible Q :=
  local_cubic _ (eta_lead k) (eta_below k) (eta_phi k h) hζ

theorem eta_branches {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 3) (j : Fin 3) :
    Newton.phi (laurentExpand 3 (by decide) (etaLaurent k)) (branch (etaLaurent k) (ζ^j.val)) = 0 ∧
    IsLeast {r : ℚ | ∃ n : ℤ, (branch (etaLaurent k) (ζ^j.val)).coeff n ≠ 0 ∧ r = (n : ℚ) / 3}
      (-1 / 3) :=
  ⟨branch_phi _ (eta_lead k) (eta_below k) (eta_phi k h) hζ j,
    branch_valuation _ (pow_ne_zero j.val (hζ.ne_zero (by decide)))⟩

end Q494.Puiseux67


