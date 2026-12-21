import Q494.DoubleJoin

namespace Q494
open Polynomial

theorem wm_D_zero (p : ℕ) : (franelD (X : (ZMod p)[X])).coeff 0 = 1 := by
  simp [franelD, pow_two]

theorem wm_degree (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    let A := (franelA p).map (Int.castRingHom (ZMod p))
    let B := doubleLog p
    let W := A^2 + A * doubleTheta p B - B * doubleTheta p A
    let T := A * franelD X ^ ((p-1)/2)
    (W-T).natDegree < p^2 ∧ (W+T).coeff 0 ≠ 0 := by
  intro A B W T
  have hA : A.natDegree ≤ p-1 := natDegree_map_le.trans (franelA_degree p)
  have hB : B.natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change (Polynomial.lcoeff (ZMod p) k)
      (∑ j ∈ Finset.range p, monomial j (doubleRed p (logCoeff (p^2) j))) = _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    change (monomial j (doubleRed p (logCoeff (p^2) j))).coeff k = 0
    have := Finset.mem_range.mp hj
    simp [coeff_monomial, show j ≠ k by omega]
  have ht (F : (ZMod p)[X]) (h : F.natDegree ≤ p-1) :
      (doubleTheta p F).natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change (X * derivative F).coeff k = _
    cases k with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul, coeff_derivative, natDegree_le_iff_coeff_eq_zero.mp h _ hk]
      simp
  have hd (n : ℕ) : (franelD (X : (ZMod p)[X]) ^ n).natDegree ≤ 2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
      unfold franelD
      compute_degree!
  have hm {F G : (ZMod p)[X]} (hf : F.natDegree ≤ p-1) (hg : G.natDegree ≤ p-1) :
      (F*G).natDegree < p^2 :=
    lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hf hg))
      (by nlinarith [Nat.sub_le p 1])
  constructor
  · unfold W T
    rw [pow_two A]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (hm hA ((hd _).trans (by omega))))
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (hm hB (ht A hA)))
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (hm hA hA) (hm hA (ht B hB)))
  · have ha : A.coeff 0 = 1 := by
      unfold A
      rw [coeff_map, franelA_coeff, if_pos (show 0 < p by omega)]
      simp [franelFourth]
    have ht0 (F : (ZMod p)[X]) : (doubleTheta p F).coeff 0 = 0 := by
      change (X * derivative F).coeff 0 = _
      simp
    have coeff_mul_zero (F G : (ZMod p)[X]) :
        (F * G).coeff 0 = F.coeff 0 * G.coeff 0 := by simp
    have hd0 (n : ℕ) : (franelD (X : (ZMod p)[X]) ^ n).coeff 0 = 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, coeff_mul_zero, ih, wm_D_zero, one_mul]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 2) h'
      omega
    unfold W T
    rw [pow_two A]
    simpa only [coeff_add, coeff_sub, coeff_mul_zero, ha, ht0, hd0, mul_zero,
      one_mul, add_zero, sub_zero, one_add_one_eq_two] using h2

end Q494
