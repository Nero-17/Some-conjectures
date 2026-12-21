import Q494.PrimeJoin
import Q494.PEFinal
import Q494.InertTail
import Q494.T1LiftTrace
import Q494.PhiLift
import Q494.Digit
import Q494.ModularLevel
import Q494.T2CurveValue
import Q494.NoTripleRoot
import Q494.T1Full
import Q494.T3
import Q494.CertificateCheck
import Q494.T1Branches
import Q494.T1CMArithmetic
import Q494.T2Full
import Q494.T2Diagonal
import Q494.T2LocalRing
import Q494.T3Laurent
import Q494.A39H3Wrapper

namespace Q494

/- Project-level export of the all-n divisibility assertion. This is the
   theorem-level connection for the third assertion, independent of the
   conditional T1/T2 interfaces below. -/
theorem q494_third_assertion (n : ℕ) (hn : 0 < n) :
    (n : ℤ) ∣ V n := by
  exact V_divisible n hn

/-! This bundle records only the newly verified local algebra. Its hypotheses
are the paper-level transport and reflection interfaces, so it is not a
replacement for the universal T1/T2 theorems. -/
theorem t1_t2_local_algebra_audit
    {u : ℝ} (hu : u^2 - 30 * u + 25 = 0) (hu_pos : 0 < u) (hu_gt : 15 < u)
    {p A thetaA B thetaB B4 V chi s10 : ℤ} (hp : p ≠ 0)
    (hweighted : p^2 ∣ (4 * thetaA + A) - p * (A + thetaB + B4))
    (hbracket : p ∣ (A + thetaB + B4) - chi)
    (hB4 : 4 * B4 = B)
    (href2 : V = -(4 * thetaA + A) + p * (4 * thetaB + B) + 4 * p * A + 4 * p * s10) :
    (u + 6 + 25 / u = 36) ∧
      (p^2 ∣ V - p * (3 * chi + 4 * s10)) := by
  constructor
  · exact cm_parameter_value hu hu_pos hu_gt
  · exact weighted_reflection_terminal hp hweighted hbracket hB4 href2

theorem t1_audit_bundle {p x t : ℤ} {n : ℕ}
    (coeff : Fin n → ℤ) (powterm : Fin n → ℤ)
    (hroot : x - t + ∑ i, coeff i * powterm i = 0)
    (hcoeff : ∀ i, p ^ 2 ∣ coeff i) :
    p ^ 2 ∣ x - t := by
  exact unit_root_to_trace_mod_p_sq_of_coefficients coeff powterm hroot hcoeff

theorem t1_audit_small_primes :
    (U 3 = 1911 ∧ (9 : ℤ) ∣ U 3 - 3) ∧
    (U 5 = 15468845 ∧ (25 : ℤ) ∣ U 5 - 20) ∧
    (U 7 = 174707360611 ∧ (49 : ℤ) ∣ U 7) :=
  small_prime_join

theorem t3_certificate_lengths :
    h.length = 19 ∧ R1.length = 99 ∧ R2.length = 93 ∧ R3.length = 107 :=
  certificate_data_lengths

theorem t3_certificate_data_audit :
    (cert.map (fun xs => xs.length)) = [19,99,93,107] ∧
    (cert.map (fun xs => validRows xs xs.length)).all id := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem t3_S_row36_bridge (k : ℕ) :
    S k = OMA.S_oeis_a202750.row 36 k := by
  exact bridge_S_row_36 k

theorem t3_V_oma_bridge (n : ℕ) :
    V n = ∑ k ∈ Finset.range n,
      ((8 * k + 7 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 36 k := by
  exact V_eq_OMA_sum n

theorem t1_branch_arithmetic : Matrix.det det31Matrix = 31 ∧ (Matrix.det det31Matrix : ℤ) ≠ 0 := by
  exact ⟨det31Matrix_det, determinant31_nonzero⟩


theorem t1_cm_branch_arithmetic {g : ℕ} (hg : 0 < g) (hgd : g ∣ 30) :
    g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 10 ∨ g = 15 ∨ g = 30 := by
  exact positive_dvd_30_cases hg hgd

theorem t1_cm_complement_symmetry {g x y : ℤ} (hg : g ∣ 30) :
    g * x^2 + (30 / g) * y^2 = (30 / g) * y^2 + g * x^2 := by
  exact cm_norm_complement hg
theorem t1_cm_trace_arithmetic_audit {p x y : ℤ} :
    (p = x^2 + 30 * y^2 → 4 * x^2 - 2 * p = 2 * x^2 - 60 * y^2) ∧
    (p = 3 * x^2 + 10 * y^2 → 12 * x^2 - 2 * p = 6 * x^2 - 20 * y^2) ∧
    (p = 2 * x^2 + 15 * y^2 → 8 * x^2 - 2 * p = 4 * x^2 - 30 * y^2) ∧
    (p = 5 * x^2 + 6 * y^2 → 2 * p - 20 * x^2 = -10 * x^2 + 12 * y^2) := by
  exact ⟨cm_split_trace_g1, cm_split_trace_g3, cm_split_trace_g2, cm_split_trace_g5⟩
theorem t2_audit_bundle
    {p : ℕ} {A thetaB B4 chi : ℤ} {m : ℕ}
    (weights : Fin m → ℤ) (localError : Fin m → ℤ)
    (hA : (p : ℤ)^2 ∣ A) (hB4 : (p : ℤ) ∣ B4)
    (htransport : A + thetaB + B4 - (-chi) =
      ∑ i, weights i * localError i)
    (hlocal : ∀ i, (p : ℤ) ∣ localError i) :
    Congruent (p : ℤ) (A + thetaB + B4) (-chi) := by
  exact global_inert_bracket weights localError hA hB4 htransport hlocal

theorem t2_minimal_audit
    {p : ℕ} {A thetaB B4 chi : ℤ} {m : ℕ}
    (weights : Fin m → ℤ) (localError : Fin m → ℤ)
    (htransport : A + thetaB + B4 - (-chi) =
      ∑ i, weights i * localError i)
    (hlocal : ∀ i, (p : ℤ) ∣ localError i) :
    Congruent (p : ℤ) (A + thetaB + B4) (-chi) := by
  exact global_inert_bracket_minimal weights localError htransport hlocal

theorem t2_local_error_components_audit {p : ℤ} {m : ℕ}
    (dwork newton sqrt : Fin m → ℤ)
    (hdwork : ∀ i, p ∣ dwork i)
    (hnewton : ∀ i, p^2 ∣ newton i)
    (hsqrt : ∀ i, p^2 ∣ sqrt i)
    (weights : Fin m → ℤ) :
    p ∣ ∑ i, weights i * (dwork i + newton i + sqrt i) :=
  local_error_components_mod_p_sq dwork newton sqrt hdwork hnewton hsqrt weights
theorem t2_diagonal_arithmetic_audit :
    Phi 36 36 = 0 ∧
    PhiX 36 36 = -40320000 ∧ PhiY 36 36 = -40320000 ∧
    PhiXX 36 36 = -4428000 ∧ PhiYY 36 36 = -4428000 ∧
    PhiXY 36 36 = -6220000 ∧
    D (1 / 36) = (50 : ℚ) / 81 ∧
    thetaD (1 / 36) / D (1 / 36) = (-7 : ℚ) / 10 := by
  have h0 := phi_diagonal
  have h1 := phi_first_derivatives_diagonal
  have h2 := phi_second_derivatives_diagonal
  have h3 := D_at_a
  have h4 := thetaD_ratio_at_a
  rcases h1 with ⟨h1X, h1Y⟩
  rcases h2 with ⟨h2XX, h2YY, h2XY⟩
  exact ⟨h0, h1X, h1Y, h2XX, h2YY, h2XY, h3, h4⟩
theorem t1_cm_matrix_determinants {p x y : ℤ} :
    (p = x^2 + 30 * y^2 → Matrix.det (cmMatrix 1 x y) = p) ∧
    (p = 2 * x^2 + 15 * y^2 → Matrix.det (cmMatrix 2 x y) = 2 * p) ∧
    (p = 3 * x^2 + 10 * y^2 → Matrix.det (cmMatrix 3 x y) = 3 * p) ∧
    (p = 5 * x^2 + 6 * y^2 → Matrix.det (cmMatrix 5 x y) = 5 * p) := by
  exact ⟨fun h => cmMatrix_det_g1 h, fun h => cmMatrix_det_g2 h,
    fun h => cmMatrix_det_g3 h, fun h => cmMatrix_det_g5 h⟩

theorem t1_cm_matrix_determinant_general_audit {g c p x y : ℤ}
    (hgc : g * c = 30)
    (hp : p = g * x^2 + c * y^2) :
    Matrix.det (cmMatrix g x y) = g * p :=
  cmMatrix_det_general hgc hp

theorem t1_cm_fixed_polynomial_discriminant_audit (y : ℤ) :
    (0 : ℤ)^2 - 4 * (10 * y) * (3 * y) = -120 * y^2 :=
  cm_fixed_polynomial_discriminant y

theorem t2_polynomial_identity_audit (X Y : ℚ) :
    Phi X X = -(X + 9) * (X + 4)^2 * (X - 1) * (X - 4) * (X - 36) ∧
    Phi 0 Y = (Y - 12)^4 := by
  exact ⟨phi_diagonal_factorization X, phi_at_zero Y⟩

theorem t2_theta_alpha_ratio_audit : thetaAlphaRatioDiag = (6 : ℚ) / 5 := theta_alpha_ratio_diagonal

theorem t2_diagonal_implicit_audit :
    YxDiag = -1 ∧ YxxDiag = (4 : ℚ) / 45 ∧ alphaDiag = -1 :=
  implicit_diagonal_values

theorem t2_diagonal_J_C_audit :
    JDiag = 9 ∧ CDiag = (-1 : ℚ) / 2 :=
  diagonal_J_C_values

theorem t2_newton_square_truncation_audit {p z : ℤ} :
    p^2 ∣ (1 + p * z)^2 - (1 + 2 * p * z) :=
  one_add_p_multiple_sq_mod_sq

theorem t2_scaled_newton_square_truncation_audit {p z J : ℤ} :
    p^2 ∣ (J * (1 + p * z))^2 - J^2 * (1 + 2 * p * z) :=
  scaled_one_add_p_multiple_sq_mod_sq

theorem t2_r_square_factorization_audit {p z J R : ℤ}
    (hR : R = J * (1 + p * z)) :
    p^2 ∣ R^2 - J^2 * (1 + 2 * p * z) :=
  r_square_first_order_from_factorization hR



theorem t3_divisibility_audit (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ V n := by
  exact V_divisible n hn

#print axioms t1_audit_bundle
#print axioms t1_t2_local_algebra_audit
#print axioms t3_certificate_lengths
#print axioms t3_certificate_data_audit
#print axioms t1_branch_arithmetic
#print axioms t1_cm_branch_arithmetic
#print axioms t1_cm_complement_symmetry
#print axioms t1_cm_trace_arithmetic_audit
#print axioms t2_minimal_audit
#print axioms KernelCert.certificate_laurent_identity
#print axioms q494_third_assertion
#print axioms t3_divisibility_audit

#print axioms prime_U_reflection
#print axioms prime_V_reflection
#print axioms prime_V_from_jets
#print axioms prime_U_inert
#print axioms paule_schneider_of_dougall
#print axioms franelEA_dvd
#print axioms franel_digit
#print axioms cm_lift_trace
#print axioms no_triple_root
end Q494












