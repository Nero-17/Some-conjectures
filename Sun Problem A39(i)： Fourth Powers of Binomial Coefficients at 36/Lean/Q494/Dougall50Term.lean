import Q494.Dougall50Defs

namespace Q494

private theorem d50_scalar (a n k : ℚ) (ha : 0 < a) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    (-(n+1) / ((k+1)*(1+a+n+1+k)) - (-n+k) / ((k+1)*(1+a+n))) =
    -(a+1+k) / ((1+a+n)*(1+a+n+1+k)) := by
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem d50_term (n k : ℕ) (a b c : ℚ) (ha : 0 < a) (hb : 0 < 1+a-b)
    (hc : 0 < 1+a-c) :
    d50F (n+1) (k+1) a b c - d50F n (k+1) a b c =
      d50C n a b c * d50F n k (a+2) (b+1) (c+1) := by
  have hshift (x : ℚ) (hx : 0 < x) :
      dougallRising (x+1) k = dougallRising x k * (x+k) / x := by
    apply (eq_div_iff hx.ne').2
    rw [mul_comm, ← d50_head, d50_tail]
  unfold d50F d50C
  rw [Nat.factorial_succ]
  push_cast
  rw [show 1+a+((n:ℚ)+1) = 1+a+n+1 by ring,
      show 1+(a+2)-(b+1) = 1+a-b+1 by ring,
      show 1+(a+2)-(c+1) = 1+a-c+1 by ring,
      show 1+(a+2)+(n:ℚ) = 1+a+n+1+1 by ring,
      show a+(n:ℚ)+1 = 1+a+n by ring]
  simp only [d50_head a k, d50_head b k, d50_head c k,
    d50_head (1+a-b) k, d50_head (1+a-c) k, d50_head (1+a+n) k,
    d50_tail (1+a+n+1) k, d50_head (-((n:ℚ)+1)) k, d50_tail (-(n:ℚ)) k]
  rw [show -((n:ℚ)+1)+1 = -(n:ℚ) by ring,
      show dougallRising (a+2) k = dougallRising (a+1) k * (a+1+k) / (a+1) by
        rw [show a+2 = a+1+1 by ring, hshift (a+1) (by positivity)],
      hshift (1+a+n+1) (by positivity)]
  have h := d50_scalar a n k ha (by positivity) (by positivity)
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 : a + 2 ≠ 0 := by positivity
  have h3 : 1 + a + (n:ℚ) + 1 ≠ 0 := by positivity
  have h0 := ha.ne'
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h ⊢
  let common := ((a+2*((k:ℚ)+1)) * dougallRising (a+1) k * b * dougallRising (b+1) k *
      c * dougallRising (c+1) k * dougallRising (-(n:ℚ)) k *
      (k.factorial:ℚ)⁻¹ * (1+a-b)⁻¹ * (dougallRising (1+a-b+1) k)⁻¹ *
      (1+a-c)⁻¹ * (dougallRising (1+a-c+1) k)⁻¹ *
      (dougallRising (1+a+n+1) k)⁻¹)
  have step := congrArg (fun x : ℚ => common * x) h
  have scale (x y : ℚ) (hy : y ≠ 0) : x = y * y⁻¹ * x := by
    rw [mul_inv_cancel₀ hy, one_mul]
  refine Eq.trans ?_ (Eq.trans step ?_)
  · refine Eq.trans ?_ (scale _ _ h0).symm
    unfold common
    ring
  · refine Eq.trans (scale _ _ h1) ?_
    refine Eq.trans (scale _ _ h2) ?_
    refine Eq.trans (scale _ _ h3) ?_
    unfold common
    ring

end Q494
