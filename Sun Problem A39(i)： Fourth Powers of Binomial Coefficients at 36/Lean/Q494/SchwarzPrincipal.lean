import Q494.SchwarzCompare

namespace Q494
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem schwarz_parts_of_principal (t S a b c d e : K)
    (ht : t ≠ 0) (hd : franelD t ≠ 0)
    (hpoly : S*(t*franelD t)^2 = a+b*t+c*t^2+d*t^3+e*t^4)
    (ha : a = 1/2) (hb : b = 4-12) (he : e = (15/32)*64^2)
    (hp : a+b*(1/16)+c*(1/16)^2+d*(1/16)^3+e*(1/16)^4 =
      (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : a+b*(-1/4)+c*(-1/4)^2+d*(-1/4)^3+e*(-1/4)^4 =
      (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    SchwarzParts t S ((1-0^2)/2) ((1-(1/2)^2)/2) ((1-(1/2)^2)/2) 4
      ((1-(1/4)^2)/2) := by
  rw [ha, hb, he] at hp hm hpoly
  have hc : c = 112 := by
    linear_combination 1024/5 * hp + 16/5 * hm
  have hd₃ : d = 488 := by
    linear_combination 4096/5 * hp - 256/5 * hm
  have fac : franelD t = -64*(t-1/16)*(t+1/4) := by unfold franelD; ring
  have hp' : t-1/16 ≠ 0 := by
    intro h
    apply hd
    rw [fac, h, mul_zero, zero_mul]
  have hm' : t+1/4 ≠ 0 := by
    intro h
    apply hd
    rw [fac, h, mul_zero]
  refine ⟨-57/10, 17/10, ?_, by norm_num, by norm_num⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero ht hd))
  rw [hpoly, hc, hd₃, fac]
  generalize hx : t-1/16 = x at hp' ⊢
  generalize hy : t+1/4 = y at hm' ⊢
  field_simp <;> rw [← hx, ← hy] <;> ring

end Q494
