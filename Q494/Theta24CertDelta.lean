import Q494.Theta24CertEval

namespace Q494.Eta.Theta24Cert

variable {R : Type*} [CommRing R] {q : R}

set_option linter.unusedVariables false in
theorem eval_delta (hq : q ^ 19 = 0) (δ : R →+ R)
    (hm : ∀ x y, δ (x * y) = δ x * y + x * δ y) (hd : δ q = q)
    (a : List ℤ) : eval q (delta a) = δ (eval q a) := by
  have hone : δ 1 = 0 := by
    have h : δ 1 = δ 1 + δ 1 := by simpa only [one_mul, mul_one] using hm 1 1
    exact add_left_cancel (h.symm.trans (add_zero (δ 1)).symm)
  have hpow (i : ℕ) : δ (q ^ i) = (i : R) * q ^ i := by
    induction i with
    | zero => simp [hone]
    | succ i ih =>
      rw [pow_succ, hm, ih, hd, Nat.cast_succ]
      ring
  unfold eval delta
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [getD_map19 _ (Finset.mem_range.mp hi), Int.cast_mul, Int.cast_natCast]
  rw [← zsmul_eq_mul, map_zsmul, hpow, zsmul_eq_mul]
  ring

end Q494.Eta.Theta24Cert
