import Q494.InertTailPower
import Q494.InertTailChoose
import Q494.PChoose
import Q494.T2Transport

namespace Q494
open Finset

private theorem inert_rise (p j r : ℕ) :
    ((r : ZMod p)+1) * ((j+(r+1)).choose (r+1) : ZMod p) =
    ((j : ZMod p)+(r+1)) * ((j+r).choose r : ZMod p) := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (pChoose_down (j+r) j)
  dsimp only at h
  push_cast at h
  rw [← Nat.add_assoc j r 1]
  rw [show (j+r+1).choose (r+1) = (j+r+1).choose j by
        rw [← Nat.choose_symm (show j ≤ j+r+1 by omega), show j+r+1-j = r+1 by omega],
      show (j+r).choose r = (j+r).choose j by
        rw [← Nat.choose_symm (show j ≤ j+r by omega), show j+r-j = r by omega]]
  linear_combination -h

set_option maxHeartbeats 1200000 in
theorem inert_moment (p r d : ℕ) [Fact p.Prime] (hd : d + 4*r < p-1) :
    (∑ j ∈ range p, (j : ZMod p)^d * ((j+r).choose r : ZMod p)^4) = 0 := by
  induction r generalizing d with
  | zero => simpa using inert_power p d (by omega)
  | succ r ih =>
    have hn : ((r : ZMod p)+1) ≠ 0 := by
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add]
      intro he
      have := Nat.le_of_dvd (Nat.succ_pos r) ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he)
      omega
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    rw [mul_zero, mul_sum]
    calc
      _ = ∑ j ∈ range p, ∑ i ∈ range 5,
          ((r : ZMod p)+1)^(4-i) * (Nat.choose 4 i : ZMod p) *
          ((j : ZMod p)^(d+i) * ((j+r).choose r : ZMod p)^4) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm _ ((j : ZMod p)^d), mul_assoc, ← mul_pow,
          inert_rise p j r, mul_pow, add_pow, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
      _ = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun i hi => ?_
        have := mem_range.mp hi
        rw [← mul_sum, ih (d+i) (by omega), mul_zero]

theorem inert_tail (p r : ℕ) [Fact p.Prime] (hr : 4*r < p-1) :
    franelCoeff p (p-1-r) = 0 := by
  unfold franelCoeff
  calc
    _ = ∑ j ∈ range p, ((p-1-r).choose j : ZMod p)^4 := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      simp [Nat.choose_eq_zero_of_lt (show p-1-r < j by omega)]
    _ = ∑ j ∈ range p, ((j+r).choose r : ZMod p)^4 :=
      sum_congr rfl fun j hj => inert_choose p r j (by omega) (mem_range.mp hj)
    _ = 0 := by simpa using inert_moment p r 0 (by omega)

theorem inert_truncation {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime]
    (φ : ZMod p →+* K) (a : K) :
    (∑ n ∈ range (3*(p-1)/4+1), φ (franelCoeff p n) * a^n) =
      ∑ n ∈ range p, φ (franelCoeff p n) * a^n := by
  have hp := (Fact.out : p.Prime).pos
  apply sum_subset (range_mono (by omega))
  intro n hn hnot
  rw [mem_range] at hn hnot
  have h := inert_tail p (p-1-n) (by omega)
  rw [show p-1-(p-1-n) = n by omega] at h
  rw [h, map_zero, zero_mul]

end Q494

