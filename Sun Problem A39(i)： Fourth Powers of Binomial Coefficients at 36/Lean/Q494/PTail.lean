import Q494.PRecurrence

namespace Q494

def franelLCoeff (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => a 1 - 2*a 0
  | n+2 => ((n : ℤ)+2)^3 * a (n+2) -
      2*(2*((n : ℤ)+2)-1)*(3*((n : ℤ)+2)^2-3*((n : ℤ)+2)+1)*a (n+1) -
      4*((n : ℤ)+1)*(4*((n : ℤ)+2)-5)*(4*((n : ℤ)+2)-3)*a n

theorem franelLCoeff_full (k : ℕ) : franelLCoeff franelFourth k = 0 := by
  match k with
  | 0 => rfl
  | 1 => norm_num [franelLCoeff, franelFourth_initial.1, franelFourth_initial.2]
  | n+2 => exact franelFourth_recurrence n

theorem franelLCoeff_truncated (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    franelLCoeff (fun i => if i < p then franelFourth i else 0) k =
      if k = p then -(p : ℤ)^3 * franelFourth p
      else if k = p+1 then -4*(p : ℤ)*(16*(p : ℤ)^2-1)*franelFourth (p-1)
      else 0 := by
  match k with
  | 0 => simp [franelLCoeff, show 0 ≠ p by omega]
  | 1 =>
    norm_num [franelLCoeff, show p ≠ 0 by omega, show 1 ≠ p by omega, show 1 ≠ p+1 by omega,
      show 1 < p by omega, show 0 < p by omega, franelFourth_initial.1, franelFourth_initial.2]
  | n+2 =>
    by_cases h : n+2 < p
    · simp only [franelLCoeff, if_pos h, if_pos (show n+1 < p by omega),
        if_pos (show n < p by omega), if_neg (show n+2 ≠ p by omega),
        if_neg (show n+2 ≠ p+1 by omega)]
      exact franelFourth_recurrence n
    by_cases he : n+2 = p
    · subst p
      simp only [franelLCoeff, if_neg (lt_irrefl _), if_pos (show n+1 < n+2 by omega),
        if_pos (show n < n+2 by omega), if_true, Nat.cast_add, Nat.cast_ofNat]
      linear_combination franelFourth_recurrence n
    by_cases ht : n+2 = p+1
    · have heq : p = n+1 := by omega
      subst p
      simp only [franelLCoeff, if_neg (show ¬ n+2 < n+1 by omega),
        if_neg (lt_irrefl _), if_pos (show n < n+1 by omega),
        if_neg (show n+2 ≠ n+1 by omega), if_true, Nat.cast_succ, Nat.add_sub_cancel]
      ring
    simp [franelLCoeff, h, he, ht, show ¬ n+1 < p by omega, show ¬ n < p by omega]

theorem franelFourth_pred_dvd (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ franelFourth (p-1) := by
  unfold franelFourth
  rw [Nat.sub_add_cancel hp.pos]
  exact pChoose_sum_pred_dvd p hp

theorem franelLCoeff_truncated_dvd (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p : ℤ)^2 ∣ franelLCoeff (fun i => if i < p then franelFourth i else 0) k := by
  rw [franelLCoeff_truncated p hp.two_le k]
  split
  · exact ⟨-(p : ℤ)*franelFourth p, by ring⟩
  split
  · obtain ⟨a, ha⟩ := franelFourth_pred_dvd p hp
    rw [ha]
    exact ⟨-4*(16*(p : ℤ)^2-1)*a, by ring⟩
  exact dvd_zero _

end Q494
