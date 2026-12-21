import Mathlib

namespace Q494

/-- The cubic correspondence polynomial used in the weighted branch. -/
def Phi (X Y : ℚ) : ℚ :=
  X^4 + Y^4 - X^3 * Y^3 + 12 * X^2 * Y^2 * (X + Y)
    + 18 * X * Y * (X^2 + Y^2) - 48 * (X^3 + Y^3)
    + 387 * X^2 * Y^2 + 288 * X * Y * (X + Y)
    + 864 * (X^2 + Y^2) - 9568 * X * Y - 6912 * (X + Y) + 20736

def PhiX (X Y : ℚ) : ℚ :=
  4 * X^3 - 3 * X^2 * Y^3 + 36 * X^2 * Y^2 + 24 * X * Y^3
    + 54 * X^2 * Y + 18 * Y^3 - 144 * X^2 + 774 * X * Y^2
    + 576 * X * Y + 288 * Y^2 + 1728 * X - 9568 * Y - 6912

def PhiY (X Y : ℚ) : ℚ :=
  4 * Y^3 - 3 * X^3 * Y^2 + 36 * X^2 * Y^2 + 24 * X^3 * Y
    + 54 * X * Y^2 + 18 * X^3 - 144 * Y^2 + 774 * X^2 * Y
    + 576 * X * Y + 288 * X^2 + 1728 * Y - 9568 * X - 6912

def PhiXX (X Y : ℚ) : ℚ :=
  12 * X^2 - 6 * X * Y^3 + 72 * X * Y^2 + 24 * Y^3 + 108 * X * Y
    - 288 * X + 774 * Y^2 + 576 * Y + 1728

def PhiYY (X Y : ℚ) : ℚ :=
  12 * Y^2 - 6 * X^3 * Y + 72 * X^2 * Y + 24 * X^3 + 108 * X * Y
    - 288 * Y + 774 * X^2 + 576 * X + 1728

def PhiXY (X Y : ℚ) : ℚ :=
  -9 * X^2 * Y^2 + 72 * X^2 * Y + 72 * X * Y^2 + 54 * X^2
    + 54 * Y^2 + 1548 * X * Y + 576 * X + 576 * Y - 9568

def D (t : ℚ) : ℚ := (1 - 16 * t) * (1 + 4 * t)

def thetaD (t : ℚ) : ℚ := t * (-12 - 128 * t)

theorem phi_diagonal_factorization (X : ℚ) :
    Phi X X = -(X + 9) * (X + 4)^2 * (X - 1) * (X - 4) * (X - 36) := by
  simp [Phi]
  ring

theorem phi_at_zero (Y : ℚ) :
    Phi 0 Y = (Y - 12)^4 := by
  simp [Phi]
  ring

theorem candidate_cubic_identity (X : ℚ) :
    (X - 4)^3 - 66 * (X - 4) - 164 = X^3 - 12 * X^2 - 18 * X + 36 := by
  ring

theorem phi_diagonal : Phi 36 36 = 0 := by
  norm_num [Phi]

theorem phi_first_derivatives_diagonal :
    PhiX 36 36 = -40320000 ∧ PhiY 36 36 = -40320000 := by
  norm_num [PhiX, PhiY]

theorem phi_second_derivatives_diagonal :
    PhiXX 36 36 = -4428000 ∧ PhiYY 36 36 = -4428000 ∧
      PhiXY 36 36 = -6220000 := by
  norm_num [PhiXX, PhiYY, PhiXY]

def YxDiag : ℚ := -(PhiX 36 36) / PhiY 36 36

def YxxDiag : ℚ := -(PhiXX 36 36 + 2 * PhiXY 36 36 * YxDiag +
    PhiYY 36 36 * YxDiag^2) / PhiY 36 36

def alphaDiag : ℚ := (36 / 36) * YxDiag

theorem implicit_diagonal_values :
    YxDiag = -1 ∧ YxxDiag = (4 : ℚ) / 45 ∧ alphaDiag = -1 := by
  have h1 := phi_first_derivatives_diagonal
  have h2 := phi_second_derivatives_diagonal
  rcases h1 with ⟨h1X, h1Y⟩
  rcases h2 with ⟨h2XX, h2YY, h2XY⟩
  simp [YxDiag, YxxDiag, alphaDiag, h1X, h1Y, h2XX, h2YY, h2XY]
  norm_num

def alphaXDiag : ℚ :=
  YxDiag / 36 + YxxDiag - YxDiag^2 / 36

def thetaAlphaRatioDiag : ℚ :=
  -(36 * alphaXDiag) / alphaDiag

theorem theta_alpha_ratio_diagonal :
    thetaAlphaRatioDiag = (6 : ℚ) / 5 := by
  have h := implicit_diagonal_values
  rcases h with ⟨hyx, hyxx, halpha⟩
  simp [thetaAlphaRatioDiag, alphaXDiag, hyx, hyxx, halpha]
  norm_num

theorem D_at_a : D (1 / 36) = (50 : ℚ) / 81 := by
  norm_num [D]

theorem thetaD_at_a : thetaD (1 / 36) = (-35 : ℚ) / 81 := by
  norm_num [thetaD]

theorem thetaD_ratio_at_a : thetaD (1 / 36) / D (1 / 36) = (-7 : ℚ) / 10 := by
  rw [D_at_a, thetaD_at_a]
  norm_num

def JDiag : ℚ := 9 * D (1 / 36) / (alphaDiag^2 * D (1 / 36))

def CDiag : ℚ := ((alphaDiag - 1) * (thetaD (1/36) / D (1/36)) -
  2 * thetaAlphaRatioDiag) / 2

theorem diagonal_J_C_values : JDiag = 9 ∧ CDiag = (-1 : ℚ) / 2 := by
  constructor
  · rw [JDiag, implicit_diagonal_values.2.2, D_at_a]
    norm_num
  · rw [CDiag, implicit_diagonal_values.2.2, thetaD_ratio_at_a, theta_alpha_ratio_diagonal]
    norm_num

theorem diagonal_auxiliary_values :
    (-(PhiX 36 36) / PhiY 36 36) = -1 ∧
    (9 * D (1 / 36) / ((-1)^2 * D (1 / 36))) = 9 ∧
    ((-9 : ℚ) / (2 * 9)) = (-1 : ℚ) / 2 := by
  have h := phi_first_derivatives_diagonal
  rcases h with ⟨hX, hY⟩
  rw [hX, hY, D_at_a]
  norm_num

end Q494







