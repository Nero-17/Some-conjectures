import Mathlib

namespace Q494

theorem pChoose_sum_extend (n N : ℕ) (h : n ≤ N) :
    (∑ j ∈ Finset.range (N+1), (n.choose j : ℤ)^4) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)^4 := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro j _ hj
  rw [Finset.mem_range] at hj
  simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem pChoose_sum_pred_dvd (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ ∑ j ∈ Finset.range p, ((p-1).choose j : ℤ)^4 := by
  have term (j : ℕ) (hj : j < p) : ((p-1).choose j : ZMod p)^4 = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (p.choose (j+1) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (Nat.succ_ne_zero j) hj)
      have pascal : p.choose (j+1) = (p-1).choose j + (p-1).choose (j+1) := by
        simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] using Nat.choose_succ_succ (p-1) j
      rw [pascal, Nat.cast_add] at e
      rw [eq_neg_of_add_eq_zero_right e]
      convert ih (by omega) using 1
      ring
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_natCast]
  rw [Finset.sum_congr (rfl : Finset.range p = Finset.range p)
    (fun j hj => term j (Finset.mem_range.mp hj))]
  simp

end Q494
