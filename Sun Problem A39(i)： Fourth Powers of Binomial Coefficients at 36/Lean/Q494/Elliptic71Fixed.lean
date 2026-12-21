import Mathlib

namespace Q494.Elliptic71Fixed

noncomputable def representative (a : ℤ) : ℂ := ((a : ℂ) + Complex.I) / 10

def stabilizer (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, -1; 10, -a]

def fixes (M : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : Prop :=
  ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) ≠ 0 ∧
  ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) = z

def inW2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = 2 ∧ 2 ∣ M 0 0 ∧ 2 ∣ M 1 1 ∧ 10 ∣ M 1 0

theorem elliptic (a : ℤ) (ha : a = 3 ∨ a = -3) :
    0 < (representative a).im ∧
    (stabilizer a).det = 1 ∧ 10 ∣ stabilizer a 1 0 ∧
    stabilizer a ^ 2 = -1 ∧
    fixes (stabilizer a) (representative a) ∧
    inW2 (stabilizer a + 1) ∧
    fixes (stabilizer a + 1) (representative a) := by
  have hsq : stabilizer a ^ 2 = -1 := by
    rcases ha with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [stabilizer, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hw : inW2 (stabilizer a + 1) := by
    rcases ha with rfl | rfl <;>
      norm_num [inW2, stabilizer, Matrix.det_fin_two, Matrix.one_apply]
  have hf (b : ℤ) :
      (10 : ℂ) * representative a + ((-a + b : ℤ) : ℂ) ≠ 0 ∧
      (((a + b : ℤ) : ℂ) * representative a + (-1 : ℤ)) /
        (10 * representative a + ((-a + b : ℤ) : ℂ)) = representative a := by
    unfold representative
    push_cast
    rw [show (10 : ℂ) * ((a + Complex.I) / 10) + (-↑a + ↑b) = Complex.I + b by ring]
    have hn : Complex.I + (b : ℂ) ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp at hi
    refine ⟨hn, (div_eq_iff hn).2 ?_⟩
    rcases ha with rfl | rfl <;> push_cast <;> linear_combination -Complex.I_sq / 10
  refine ⟨?_, ?_, ?_, hsq, ?_, hw, ?_⟩
  · rw [representative, div_eq_mul_inv]
    norm_num [Complex.mul_im]
  · rcases ha with rfl | rfl <;> norm_num [stabilizer, Matrix.det_fin_two]
  · exact dvd_refl 10
  · simpa [fixes, stabilizer] using hf 0
  · simpa [fixes, stabilizer, Matrix.one_apply] using hf 1

end Q494.Elliptic71Fixed
