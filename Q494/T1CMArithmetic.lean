import Mathlib

namespace Q494

/-- The positive divisors of 30 are exactly the eight branch labels used by
 the CM split. This is the arithmetic part of the branch classification. -/
theorem positive_dvd_30_cases {g : ℕ} (hg : 0 < g) (hgd : g ∣ 30) :
    g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 10 ∨ g = 15 ∨ g = 30 := by
  have hle : g ≤ 30 := Nat.le_of_dvd (by norm_num) hgd
  interval_cases g <;> simp_all

/-- Each allowed branch label has the complementary quotient 30/g. -/
theorem branch_complements :
    (30 / 1 = 30) ∧ (30 / 2 = 15) ∧ (30 / 3 = 10) ∧
    (30 / 5 = 6) ∧ (30 / 6 = 5) ∧ (30 / 10 = 3) ∧
    (30 / 15 = 2) ∧ (30 / 30 = 1) := by norm_num

/-- The quadratic-form norm used in the CM branch is symmetric under
 exchanging the two complementary labels. -/
theorem cm_norm_complement {g x y : ℤ} (hg : g ∣ 30) :
    g * x^2 + (30 / g) * y^2 =
      (30 / g) * y^2 + g * x^2 := by ring

/-- Arithmetic form of the four split-prime trace values used by T1. -/
theorem cm_split_trace_g1 {p x y : ℤ} (hp : p = x^2 + 30 * y^2) :
    4 * x^2 - 2 * p = 2 * x^2 - 60 * y^2 := by nlinarith

theorem cm_split_trace_g3 {p x y : ℤ} (hp : p = 3 * x^2 + 10 * y^2) :
    12 * x^2 - 2 * p = 6 * x^2 - 20 * y^2 := by nlinarith

theorem cm_split_trace_g2 {p x y : ℤ} (hp : p = 2 * x^2 + 15 * y^2) :
    8 * x^2 - 2 * p = 4 * x^2 - 30 * y^2 := by nlinarith

theorem cm_split_trace_g5 {p x y : ℤ} (hp : p = 5 * x^2 + 6 * y^2) :
    2 * p - 20 * x^2 = -10 * x^2 + 12 * y^2 := by nlinarith



/-- The CM norm branch with coefficients `(10,3)` matches the canonical
T1 trace interface. This is the algebraic bridge from the CM representation
`p = 10*x^2 + 3*y^2` and trace `12*y^2 - 2*p` to the normalized trace
`-(40*x^2 - 2*p)` used by `split_branch_mod_p_sq`. -/
theorem cm_g10_trace_matches_canonical {p x y t : ℤ}
    (hp : p = 10 * x^2 + 3 * y^2)
    (ht : t = 12 * y^2 - 2 * p) :
    t = -(40 * x^2 - 2 * p) := by
  nlinarith

/-- The discriminant -120 CM value gives the diagonal parameter `t=1/36`
once the chosen real branch satisfies `u^2-30u+25=0`. -/
theorem cm_parameter_value {u : ℝ}
    (hu : u^2 - 30 * u + 25 = 0)
    (hu_pos : 0 < u) (hu_gt : 15 < u) :
    u + 6 + 25 / u = 36 := by
  have hne : u ≠ 0 := ne_of_gt hu_pos
  field_simp [hne]
  nlinarith

/-- Rational form of the modular parameter identity, separated from the
analytic eta-quotient assertion. -/
theorem parameter_rational_identity {u t : ℝ}
    (hu : u ≠ 0)
    (hden : u + 6 + 25 / u ≠ 0)
    (ht : t = (u + 6 + 25 / u)⁻¹) :
    t * (u^2 + 6 * u + 25) = u := by
  rw [ht]
  have hrewrite : u + 6 + 25 / u = (u^2 + 6 * u + 25) / u := by
    field_simp [hu]
  rw [hrewrite]
  have hpoly : u^2 + 6 * u + 25 ≠ 0 := by
    intro hzero
    apply hden
    rw [hrewrite, hzero]
    simp
  rw [inv_div]
  exact div_mul_cancel₀ u hpoly

/-- CM fixed-point matrix and its determinant. -/
def cmMatrix (g x y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![g * x, -3 * y; 10 * y, g * x]

theorem cmMatrix_det (g x y : ℤ) :
    Matrix.det (cmMatrix g x y) = g^2 * x^2 + 30 * y^2 := by
  simp [cmMatrix, Matrix.det_fin_two]
  ring

/-- The reduced upper-right entry used after choosing an index j. -/
 theorem reduced_upper_right_integral {g x y p j q : ℤ}
    (hq : -3 * y - g * x * j = p * q) :
    ∃ z : ℤ, -3 * y - g * x * j = p * z := by
  exact ⟨q, hq⟩

/-- For each CM split form, the fixed-point matrix has determinant `g*p`.
These are the four concrete branches used before the modular trace step. -/
theorem cmMatrix_det_g1 {p x y : ℤ} (hp : p = x^2 + 30*y^2) :
    Matrix.det (cmMatrix 1 x y) = p := by
  rw [cmMatrix_det]
  nlinarith

theorem cmMatrix_det_g2 {p x y : ℤ} (hp : p = 2*x^2 + 15*y^2) :
    Matrix.det (cmMatrix 2 x y) = 2*p := by
  rw [cmMatrix_det]
  nlinarith

theorem cmMatrix_det_g3 {p x y : ℤ} (hp : p = 3*x^2 + 10*y^2) :
    Matrix.det (cmMatrix 3 x y) = 3*p := by
  rw [cmMatrix_det]
  nlinarith

theorem cmMatrix_det_g5 {p x y : ℤ} (hp : p = 5*x^2 + 6*y^2) :
    Matrix.det (cmMatrix 5 x y) = 5*p := by
  rw [cmMatrix_det]
  nlinarith

theorem cmMatrix_det_general {g c p x y : ℤ}
    (hgc : g * c = 30)
    (hp : p = g * x^2 + c * y^2) :
    Matrix.det (cmMatrix g x y) = g * p := by
  calc
    Matrix.det (cmMatrix g x y) = g^2 * x^2 + 30 * y^2 := cmMatrix_det g x y
    _ = g^2 * x^2 + (g * c) * y^2 := by rw [hgc]
    _ = g * (g * x^2 + c * y^2) := by ring
    _ = g * p := by rw [← hp]

/-- The trace of the fixed-point matrix is the expected linear term. -/
theorem cmMatrix_trace (g x y : ℤ) :
    Matrix.trace (cmMatrix g x y) = 2 * g * x := by
  simp [cmMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The same quotient defines the action for all four splitting forms. -/
theorem cmMatrix_fixed_point_equation (g x y z : ℂ)
    (hz : z^2 = -30) (hn : g*x + y*z ≠ 0) :
    (g*x*(z/10) - 3*y) / (10*y*(z/10) + g*x) = z/10 := by
  rw [show 10*y*(z/10) + g*x = g*x + y*z by ring]
  apply (div_eq_iff hn).2
  linear_combination (-y/10) * hz

noncomputable def cmRadical : ℂ := Complex.I * Real.sqrt 30

theorem cmRadical_sq : cmRadical ^ 2 = -30 := by
  rw [cmRadical, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cm_fixed_at_tau (g x y : ℂ) (hn : g^2*x^2 + 30*y^2 ≠ 0) :
    (g*x*(cmRadical/10) - 3*y) / (10*y*(cmRadical/10) + g*x) = cmRadical/10 := by
  apply cmMatrix_fixed_point_equation g x y cmRadical cmRadical_sq
  intro h
  apply hn
  linear_combination (g*x - y*cmRadical) * h + y^2 * cmRadical_sq

/-- The quadratic polynomial attached to `cmMatrix` has determinant as its
constant term and trace as its linear coefficient. -/
theorem cmMatrix_quadratic_data {g x y : ℤ} :
    Matrix.trace (cmMatrix g x y) = 2 * g * x ∧
      Matrix.det (cmMatrix g x y) = g^2 * x^2 + 30 * y^2 := by
  exact ⟨cmMatrix_trace g x y, cmMatrix_det g x y⟩

theorem cm_fixed_polynomial_discriminant (y : ℤ) :
    (0 : ℤ)^2 - 4 * (10 * y) * (3 * y) = -120 * y^2 := by
  ring

end Q494
