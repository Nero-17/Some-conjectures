import Q494.Theta24CertEval

namespace Q494.Eta.Theta24Cert

variable {R : Type*} [CommRing R] {q : R}

private theorem eval_one_jet (q : R) : eval q unitJet = 1 := by
  unfold eval
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [unitJet, List.getD]
  · intro i hi hne
    have h := Finset.mem_range.mp hi
    interval_cases i <;> simp_all [unitJet, List.getD]

theorem eval_prefix_zero (hq : q ^ 19 = 0) (a : List ℤ) (d : ℕ) :
    eval q (List.replicate d 0 ++ a) = q ^ d * eval q a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append]
    change eval q (shift (List.replicate d 0 ++ a)) = _
    rw [eval_shift hq, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

theorem eval_euler (hq : q ^ 19 = 0) (m n : ℕ) :
    eval q (euler m n) = ∏ i ∈ Finset.range n, (1 - q ^ (m * (i + 1))) := by
  induction n with
  | zero => simp [euler, eval_one_jet]
  | succ n ih =>
    rw [euler, factor, eval_sub q, eval_prefix_zero hq, ih, Finset.prod_range_succ]
    ring

end Q494.Eta.Theta24Cert
