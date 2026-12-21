import Q494.Dougall50Term
import Q494.Dougall50Rhs
import Q494.DougallOriginal

namespace Q494
open Finset

theorem d50_sum (n : ℕ) (a b c : ℚ) (ha : 0 < a) (hb : 0 < 1+a-b)
    (hc : 0 < 1+a-c) :
    (∑ k ∈ range (n+1), d50F n k a b c) = d50R n a b c := by
  induction n generalizing a b c with
  | zero => simp [d50F, d50R, dougallRising, ha.ne']
  | succ n ih =>
    have hlast : d50F n (n+1) a b c = 0 := by
      have hz : dougallRising (-(n : ℚ)) (n+1) = 0 := by
        rw [d50_tail, neg_add_cancel, mul_zero]
      simp [d50F, hz]
    have hprev : (∑ k ∈ range (n+1+1), d50F n k a b c) = d50R n a b c := by
      rw [sum_range_succ, hlast, add_zero, ih a b c ha hb hc]
    have hshift := ih (a+2) (b+1) (c+1) (by linarith) (by linarith) (by linarith)
    suffices (∑ k ∈ range (n+1+1), d50F (n+1) k a b c) - d50R n a b c =
        d50R (n+1) a b c - d50R n a b c by linarith
    rw [d50_rhs n a b c ha hb hc, ← hprev, ← sum_sub_distrib, sum_range_succ']
    have hzero : d50F (n+1) 0 a b c - d50F n 0 a b c = 0 := by
      simp [d50F, dougallRising]
    simp only [hzero, add_zero, d50_term n _ a b c ha hb hc, ← mul_sum, hshift]

set_option maxHeartbeats 1000000 in
theorem dougall_five_four : DougallFiveFour := by
  intro n a b c ha hb hc
  have hb' : 0 < 1+a-b := by linarith
  have hc' : 0 < 1+a-c := by linarith
  refine Eq.trans ?_ (d50_sum n a b c ha hb' hc')
  refine sum_congr rfl fun k _ => ?_
  unfold d50F
  have hh := dougallRising_pos (a/2) (by positivity) k
  have hu := dougallRising_pos (1+a-b) hb' k
  have hv := dougallRising_pos (1+a-c) hc' k
  have hw := dougallRising_pos (1+a+n) (by positivity) k
  have hf : 0 < (k.factorial : ℚ) := by positivity
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination
    (dougallRising a k * dougallRising b k * dougallRising c k *
      dougallRising (-(n : ℚ)) k * (k.factorial : ℚ) * dougallRising (1+a-b) k *
      dougallRising (1+a-c) k * dougallRising (1+a+n) k) * dougall_half_shift a k

theorem paule_schneider_unconditional : PauleSchneider :=
  paule_schneider_of_five_four dougall_five_four

end Q494
