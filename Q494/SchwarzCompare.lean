import Q494.SchwarzL

namespace Q494
variable {K : Type*} [Field K] [CharZero K]

/-- Partial fractions with two unknown accessory coefficients. The last
two constraints compare the coefficients of 1/t and 1/t² at infinity. -/
def SchwarzParts (t value a b c r u : K) : Prop :=
  ∃ x y : K,
    value = a/t^2 + r/t + b/(t-1/16)^2 + x/(t-1/16) +
      c/(t+1/4)^2 + y/(t+1/4) ∧
    r+x+y = 0 ∧ a+b+c+x/16-y/4 = u

theorem schwarz_parts_unique (t value value' a b c r u : K)
    (h : SchwarzParts t value a b c r u)
    (h' : SchwarzParts t value' a b c r u) : value = value' := by
  obtain ⟨x,y,hv,hs,ht⟩ := h
  obtain ⟨x',y',hv',hs',ht'⟩ := h'
  have hx : x = x' := by
    linear_combination 4/5 * (hs-hs') + 16/5 * (ht-ht')
  have hy : y = y' := by
    linear_combination hs-hs'-hx
  rw [hv, hv', hx, hy]

set_option maxHeartbeats 2000000 in
theorem schwarz_parts_target (d : K →+ K) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (t : K) (ht : d t=1) (ht0 : t ≠ 0) (hd : franelD t ≠ 0) :
    SchwarzParts t (2*schwarzQ t-d (schwarzP t)-(schwarzP t)^2/2)
      (1/2) (3/8) (3/8) 4 (15/32) := by
  have fac : franelD t = -64*(t-1/16)*(t+1/4) := by unfold franelD; ring
  have ha : t-1/16 ≠ 0 := by
    intro h
    apply hd
    rw [fac, h, mul_zero, zero_mul]
  have hb : t+1/4 ≠ 0 := by
    intro h
    apply hd
    rw [fac, h, mul_zero]
  refine ⟨-57/10, 17/10, ?_, by norm_num, by norm_num⟩
  rw [schwarzP_deriv d mul t ht ht0 hd, schwarzP, schwarzQ, fac]
  generalize hx : t-1/16 = x at ha ⊢
  generalize hy : t+1/4 = y at hb ⊢
  field_simp
  <;> rw [← hx, ← hy]
  <;> ring

theorem schwarz_compare (d : K →+ K) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (t z : K) (ht : d t=1) (ht0 : t ≠ 0) (hd : franelD t ≠ 0)
    (h : SchwarzParts t (d (d (d z))/d z-3/2*(d (d z)/d z)^2)
      ((1-0^2)/2) ((1-(1/2)^2)/2) ((1-(1/2)^2)/2) 4 ((1-(1/4)^2)/2)) :
    d (d (d z))/d z-3/2*(d (d z)/d z)^2 =
      2*schwarzQ t-d (schwarzP t)-(schwarzP t)^2/2 := by
  apply schwarz_parts_unique _ _ _ _ _ _ _ _ _ (schwarz_parts_target d mul t ht ht0 hd)
  norm_num at h ⊢
  exact h

end Q494
