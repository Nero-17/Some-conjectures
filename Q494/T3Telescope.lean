import Q494.A39H3Wrapper

namespace Q494
open A202750 AddMonoidAlgebra

theorem t3_ct_pow (k : ℕ) :
    ct ((toL (lL 36) : L ℚ) ^ k) = (S k : ℚ) := by
  rw [bridge_S_row_36, ← ct_L_pow, ← map_toL (Int.castRingHom ℚ) (lL 36),
    ← map_pow, ct_apply, ct_apply, coeff_mapRingHom]
  rfl

theorem t3_ct_initial (A B C : L ℚ) :
    ct (7 - (th px A + th py B + th pz C)) = 7 := by
  rw [map_sub, map_add, map_add, ct_th, ct_th, ct_th]
  have h : ct (1 : L ℚ) = 1 := by
    rw [ct_apply, one_def, coeff_sgl]
    simp
  have h7 := ct_natCast_mul (R := ℚ) 7 1
  norm_num [h] at h7
  simpa using h7

theorem t3_telescope (f : ℕ → ℚ) (n : ℕ) (h0 : f 0 = 7)
    (hs : ∀ k < n, ((k : ℚ) + 2) * f (k+1) - ((k : ℚ) + 1) * f k =
      (8 * (k : ℚ) + 15) * (S (k+1) : ℚ)) :
    (Q494.V (n+1) : ℚ) = ((n : ℚ) + 1) * f n := by
  induction n with
  | zero => simp [V_one, h0]
  | succ n ih =>
    have prev := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    have step := hs n (Nat.lt_succ_self n)
    have hv : Q494.V (n+1+1) = Q494.V (n+1) + (8 * ((n+1 : ℕ) : ℤ) + 7) * S (n+1) := by
      unfold Q494.V
      rw [Finset.sum_range_succ]
    rw [hv]
    push_cast
    linear_combination prev - step

end Q494

