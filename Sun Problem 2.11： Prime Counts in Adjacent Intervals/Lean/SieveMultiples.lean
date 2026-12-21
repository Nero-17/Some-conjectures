import ProbeSeed

namespace Sun.Sieve

private theorem multiples_one_spec (d i : Nat) :
    ((1 : Nat) <<< (2 * d)).testBit i = true ↔ ∃ j < 1, i = (2 + j) * d := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · intro h
    exact ⟨0, by decide, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by omega
    subst j
    omega

/-- With enough fuel the two halves cover all indices, overlapping at the
middle index when the length is odd. -/
theorem multiples_spec (fuel d m i : Nat) (hd : 2 ≤ d) (hm : m ≤ 2 ^ fuel) :
    (multiples fuel d m).testBit i = true ↔ ∃ j < m, i = (2 + j) * d := by
  induction fuel generalizing m i with
  | zero =>
    rw [Nat.pow_zero] at hm
    by_cases h : m = 1
    · subst m
      rw [multiples, if_pos rfl]
      exact multiples_one_spec d i
    · have hm0 : m = 0 := by omega
      subst m
      simp [multiples]
  | succ fuel ih =>
    rw [multiples]
    by_cases h0 : m = 0
    · subst m
      simp
    rw [if_neg h0]
    by_cases h1 : m = 1
    · rw [if_pos h1, h1]
      exact multiples_one_spec d i
    rw [if_neg h1]
    have hhalf : (m + 1) / 2 ≤ 2 ^ fuel := by
      rw [Nat.pow_succ] at hm
      omega
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih _ _ hhalf]
    constructor
    · rintro (⟨j, hj, he⟩ | ⟨hshift, j, hj, he⟩)
      · exact ⟨j, by omega, he⟩
      · refine ⟨j + m / 2, by omega, ?_⟩
        calc
          i = i - d * (m / 2) + d * (m / 2) := (Nat.sub_add_cancel hshift).symm
          _ = (2 + j) * d + m / 2 * d := by rw [he, Nat.mul_comm d (m / 2)]
          _ = (2 + (j + m / 2)) * d := by rw [← Nat.add_mul, Nat.add_assoc]
    · rintro ⟨j, hj, he⟩
      by_cases hfirst : j < (m + 1) / 2
      · exact Or.inl ⟨j, hfirst, he⟩
      · have hshift : i = (2 + (j - m / 2)) * d + d * (m / 2) := by
          rw [he, Nat.mul_comm d (m / 2), ← Nat.add_mul, Nat.add_assoc,
            Nat.sub_add_cancel (by omega : m / 2 ≤ j)]
        refine Or.inr ⟨?_, j - m / 2, by omega, ?_⟩
        · rw [hshift]
          exact Nat.le_add_left _ _
        · rw [hshift, Nat.add_sub_cancel]

theorem factorMask_spec (d i : Nat) (hd : 2 ≤ d) :
    (factorMask d).testBit i = true ↔ i ≤ limit ∧ ∃ k : Nat, 2 ≤ k ∧ i = k * d := by
  have hdiv : limit / d ≤ limit / 2 := Nat.div_le_div_left hd (by decide)
  have hm : limit / d - 1 ≤ 2 ^ 23 :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hdiv (by decide))
  rw [factorMask, multiples_spec _ _ _ _ hd hm]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, 2 + j, by omega, rfl⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    omega
  · rintro ⟨hi, k, hk, rfl⟩
    have hle : k ≤ limit / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hi
    refine ⟨k - 2, by omega, ?_⟩
    rw [show 2 + (k - 2) = k by omega]

end Sun.Sieve
