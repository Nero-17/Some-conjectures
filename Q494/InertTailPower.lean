import Mathlib

namespace Q494

theorem inert_power (p d : ℕ) [Fact p.Prime] (hd : d < p-1) :
    (∑ j ∈ Finset.range p, (j : ZMod p)^d) = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have step (j : ℕ) :
        ((↑(j + 1) : ZMod p) ^ (d + 1) - (j : ZMod p) ^ (d + 1)) =
          ∑ k ∈ Finset.range (d + 1), (j : ZMod p) ^ k * ((d + 1).choose k : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp
    have hz : (∑ j ∈ Finset.range p,
        ∑ k ∈ Finset.range (d + 1), (j : ZMod p) ^ k * ((d + 1).choose k : ZMod p)) = 0 := by
      simp_rw [← step]
      rw [Finset.sum_range_sub (fun j : ℕ => (j : ZMod p) ^ (d + 1))]
      simp
    rw [Finset.sum_comm, Finset.sum_range_succ] at hz
    have hsmall : (∑ k ∈ Finset.range d, ∑ j ∈ Finset.range p,
        (j : ZMod p) ^ k * ((d + 1).choose k : ZMod p)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkd := Finset.mem_range.mp hk
      rw [← Finset.sum_mul, ih k hkd (by omega), zero_mul]
    have hone (n : ℕ) : n.choose 1 = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.choose_succ_succ n 0, Nat.choose_zero_right, ih, Nat.add_comm]
    have hchoose : (d+1).choose d = d+1 := by
      rw [← Nat.choose_symm (Nat.le_succ d), show d+1-d = 1 by omega, hone]
    rw [hsmall, zero_add, ← Finset.sum_mul, hchoose] at hz
    exact (mul_eq_zero.mp hz).resolve_right fun e =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < d + 1) (by omega : d + 1 < p)
        ((ZMod.natCast_eq_zero_iff (d + 1) p).mp e)

end Q494


