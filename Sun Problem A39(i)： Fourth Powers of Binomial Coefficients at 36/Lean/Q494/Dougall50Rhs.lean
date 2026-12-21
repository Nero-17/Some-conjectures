import Q494.Dougall50Defs

namespace Q494

set_option maxHeartbeats 1600000 in
theorem d50_rhs (n : ℕ) (a b c : ℚ) (ha : 0 < a) (hb : 0 < 1+a-b)
    (hc : 0 < 1+a-c) :
    d50R (n+1) a b c - d50R n a b c =
      d50C n a b c * d50R n (a+2) (b+1) (c+1) := by
  have hb' := (dougallRising_pos _ hb n).ne'
  have hc' := (dougallRising_pos _ hc n).ne'
  have hbn : 0 < 1+a-b+(n:ℚ) := by positivity
  have hcn : 0 < 1+a-c+(n:ℚ) := by positivity
  have hdiff : d50R (n+1) a b c - d50R n a b c =
      -(b*c) * dougallRising (1+a) n * dougallRising (1+a-b-c) n /
        (dougallRising (1+a-b) (n+1) * dougallRising (1+a-c) (n+1)) := by
    unfold d50R
    simp only [d50_tail]
    field_simp
    <;> ring
  have hshift : dougallRising (1+a) n * (a+(n:ℚ)+1) * (1+a+(n:ℚ)+1) =
      (a+1)*(a+2)*dougallRising (1+(a+2)) n := by
    calc
      _ = dougallRising (1+a) (n+1+1) := by
        rw [d50_tail, d50_tail, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [d50_head, d50_head, show 1+a+1+1 = 1+(a+2) by ring]
        ring
  rw [hdiff, d50_head (1+a-b), d50_head (1+a-c)]
  unfold d50C d50R
  rw [show 1+(a+2)-(b+1)-(c+1) = 1+a-b-c by ring,
      show 1+(a+2)-(b+1) = 1+a-b+1 by ring,
      show 1+(a+2)-(c+1) = 1+a-c+1 by ring]
  have hb1 := (dougallRising_pos (1+a-b+1) (by positivity) n).ne'
  have hc1 := (dougallRising_pos (1+a-c+1) (by positivity) n).ne'
  have heq : dougallRising (1+(a+2)) n =
      dougallRising (1+a) n * (a+(n:ℚ)+1) * (1+a+(n:ℚ)+1) /
        ((a+1)*(a+2)) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [hshift, mul_comm (dougallRising (1+(a+2)) n)]
  rw [heq]
  field_simp
  <;> ring

end Q494
