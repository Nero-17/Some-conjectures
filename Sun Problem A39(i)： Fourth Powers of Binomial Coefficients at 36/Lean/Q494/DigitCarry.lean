import Q494.T2Transport

namespace Q494

private theorem sum_digit_blocks (p m : ℕ) (f : ℕ → ZMod (p^2)) :
    ∑ k ∈ Finset.range (m*p), f k =
      ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range p, f (j*p+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem digit_rows (p m n : ℕ) [Fact p.Prime] (hn : n < p) :
    franelCoeff (p^2) (m*p+n) =
      ∑ j ∈ Finset.range (m+1), ∑ r ∈ Finset.range (n+1),
        ((m*p+n).choose (j*p+r) : ZMod (p^2))^4 := by
  unfold franelCoeff
  rw [Nat.add_assoc (m*p) n 1, Finset.sum_range_add, sum_digit_blocks,
    Finset.sum_range_succ _ m]
  refine congrArg (fun x => x + _) ?_
  apply Finset.sum_congr rfl
  intro j _
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro r hr hrn
  simp only [Finset.mem_range] at hr hrn
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := m*p+n) (k := j*p+r)
  rw [show (m*p+n) % p = n by simp [Nat.add_mod, Nat.mod_eq_of_lt hn],
    show (j*p+r) % p = r by simp [Nat.add_mod, Nat.mod_eq_of_lt hr],
    Nat.choose_eq_zero_of_lt (show n < r by omega), zero_mul] at h
  have hd : p ∣ (m*p+n).choose (j*p+r) := Nat.modEq_zero_iff_dvd.mp h
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow _ (by decide : 2 ≤ 4))

end Q494

