import Q494.Invariant

namespace Q494

theorem schwarz_norm {K : Type*} [Field K] [CharZero K]
    (d : K →+ K) (mul : ∀ x y, d (x*y) = d x*y + x*d y)
    (t s z v : K) (ht : d t = 1) (ht0 : t ≠ 0)
    (hs : s^2 = franelD t) (hd : franelD t ≠ 0)
    (hv : v^2*(t*s*d z) = 1) :
    d z ≠ 0 ∧ 2*d v = -((1/t+(-12-128*t)/(2*franelD t))+d (d z)/d z)*v := by
  have hz : d z ≠ 0 := by
    intro h
    simp [h] at hv
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hs0 : s ≠ 0 := by
    intro h
    apply hd
    rw [← hs, h]
    norm_num
  have h1 : d 1 = 0 := by
    have h := mul 1 1
    simp only [one_mul, mul_one] at h
    exact add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← h, add_zero])
  have hn (n : ℕ) : d (n : K) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, map_add, ih, h1, add_zero]
  have h12 : d 12 = 0 := by simpa using hn 12
  have h64 : d 64 = 0 := by simpa using hn 64
  have hds : 2*s*d s = -12-128*t := by
    have h := congrArg d hs
    simp only [franelD, pow_two, map_sub, mul, ht, h1, h12, h64] at h
    linear_combination h
  have hlog : (-12-128*t)/(2*franelD t) = d s/s := by
    rw [← hds, ← hs]
    field_simp
    <;> ring
  refine ⟨hz, ?_⟩
  rw [hlog]
  have h := congrArg d hv
  simp only [pow_two, mul, ht, h1] at h
  have he : 2*d v*(t*s*d z) = -(s*d z+t*d s*d z+t*s*d (d z))*v := by
    apply mul_left_cancel₀ hv0
    linear_combination h
  apply mul_right_cancel₀ (show t*s*d z ≠ 0 from mul_ne_zero (mul_ne_zero ht0 hs0) hz)
  rw [he]
  field_simp
  <;> ring

end Q494
