import Q494.Invariant

namespace Q494
variable {K : Type*} [Field K]

noncomputable def schwarzP (t : K) : K :=
  1/t + (-12-128*t)/(2*franelD t)

noncomputable def schwarzQ (t : K) : K :=
  -(1+15*t)/(t*franelD t)

noncomputable def schwarzTheta (d : K →+ K) (t : K) : K →+ K where
  toFun x := t * d x
  map_zero' := by simp
  map_add' := by intros; rw [map_add, mul_add]

theorem schwarzTheta_apply (d : K →+ K) (t x : K) :
    schwarzTheta d t x = t * d x := rfl

variable (d : K →+ K) (mul : ∀ x y, d (x*y) = d x*y + x*d y)
include mul

private theorem schwarzNat (n : ℕ) : d (n : K) = 0 := by
  have h := mul 1 1
  simp only [one_mul, mul_one] at h
  have h1 : d 1 = 0 := add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← h, add_zero])
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, h1, add_zero]

private theorem schwarzDiv (x y : K) (hy : y ≠ 0) :
    d (x/y) = (d x*y - x*d y)/y^2 := by
  have h := mul (x/y) y
  rw [div_mul_cancel₀ x hy] at h
  apply (eq_div_iff (pow_ne_zero 2 hy)).2
  rw [h]
  field_simp
  <;> ring

theorem schwarzD_deriv (t : K) (ht : d t = 1) :
    d (franelD t) = -12-128*t := by
  have h1 : d 1 = 0 := by simpa using schwarzNat d mul 1
  have h12 : d 12 = 0 := by simpa using schwarzNat d mul 12
  have h64 : d 64 = 0 := by simpa using schwarzNat d mul 64
  simp only [franelD, pow_two, map_sub, mul, ht, h1, h12, h64]
  ring

variable [CharZero K]

theorem schwarzP_deriv (t : K) (ht : d t = 1) (ht0 : t ≠ 0) (hd : franelD t ≠ 0) :
    d (schwarzP t) = -1/t^2 +
      (-128*(2*franelD t)-(-12-128*t)*(2*(-12-128*t)))/(2*franelD t)^2 := by
  have h1 : d 1 = 0 := by simpa using schwarzNat d mul 1
  have h2 : d 2 = 0 := by simpa using schwarzNat d mul 2
  have h12 : d 12 = 0 := by simpa using schwarzNat d mul 12
  have h128 : d 128 = 0 := by simpa using schwarzNat d mul 128
  rw [schwarzP, map_add, schwarzDiv d mul 1 t ht0,
    schwarzDiv d mul _ _ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hd),
    map_sub, map_neg, mul 128 t, mul 2 (franelD t), schwarzD_deriv d mul t ht,
    h1, h2, h12, h128, ht]
  ring

theorem schwarzQ_deriv (t : K) (ht : d t = 1) (ht0 : t ≠ 0) (hd : franelD t ≠ 0) :
    d (schwarzQ t) =
      (-15*(t*franelD t)+(1+15*t)*(franelD t+t*(-12-128*t)))/(t*franelD t)^2 := by
  have h1 : d 1 = 0 := by simpa using schwarzNat d mul 1
  have h15 : d 15 = 0 := by simpa using schwarzNat d mul 15
  rw [schwarzQ, schwarzDiv d mul _ _ (mul_ne_zero ht0 hd), map_neg, map_add,
    mul 15 t, mul t (franelD t), schwarzD_deriv d mul t ht, h1, h15, ht]
  ring

set_option maxHeartbeats 1600000 in
theorem franelL_schwarz (t : K) (ht : d t = 1) (ht0 : t ≠ 0)
    (hd : franelD t ≠ 0) (A : K) :
    franelL (schwarzTheta d t) t A = t^3 * franelD t *
      (d (d (d A)) + 3*schwarzP t*d (d A) +
       (d (schwarzP t)+4*schwarzQ t+2*(schwarzP t)^2)*d A +
       (2*d (schwarzQ t)+4*schwarzP t*schwarzQ t)*A) := by
  rw [schwarzP_deriv d mul t ht ht0 hd, schwarzQ_deriv d mul t ht ht0 hd]
  simp only [franelL, schwarzTheta_apply, mul, map_add, ht, one_mul, schwarzP, schwarzQ]
  field_simp [ht0, hd]
  <;> unfold franelD
  <;> ring

end Q494
