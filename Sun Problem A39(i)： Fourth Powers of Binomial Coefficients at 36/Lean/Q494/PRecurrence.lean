import Q494.PCert
import Q494.PChoose
import Q494.PTrunc

namespace Q494

def franelFourth (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)^4

theorem franelFourth_recurrence (n : ℕ) :
    ((n : ℤ)+2)^3 * franelFourth (n+2) -
      2*(2*((n : ℤ)+2)-1)*(3*((n : ℤ)+2)^2-3*((n : ℤ)+2)+1) * franelFourth (n+1) -
      4*((n : ℤ)+1)*(4*((n : ℤ)+2)-5)*(4*((n : ℤ)+2)-3)*franelFourth n = 0 := by
  have h := franelP_sum ((n : ℤ)+2) (n+2)
    (fun j => ((n+2).choose j : ℤ))
    (fun j => ((n+1).choose j : ℤ))
    (fun j => (n.choose j : ℤ))
    (by
      intro j _
      simpa only [Nat.cast_add, Nat.cast_ofNat] using pChoose_step (n+2) j)
    (by
      intro j _
      simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using pChoose_down (n+1) j)
    (by
      intro j _
      rw [show (n : ℤ)+2-1 = (n : ℤ)+1 by ring,
        show (n : ℤ)+2-j-1 = (n : ℤ)+1-j by ring]
      exact pChoose_down n j)
  dsimp only at h
  rw [pChoose_sum_extend (n+1) (n+2) (by omega),
      pChoose_sum_extend n (n+2) (by omega),
      Nat.choose_eq_zero_of_lt (show n+2 < n+2+1 by omega),
      show (n : ℤ)+2-1 = (n : ℤ)+1 by ring] at h
  simp only [Nat.cast_zero, mul_zero, zero_pow (by decide : 4 ≠ 0), zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem franelFourth_initial : franelFourth 0 = 1 ∧ franelFourth 1 = 2 := by
  norm_num [franelFourth, Finset.sum_range_succ]

end Q494
