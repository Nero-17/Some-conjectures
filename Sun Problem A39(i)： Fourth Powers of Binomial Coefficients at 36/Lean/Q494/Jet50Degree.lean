import Q494.WMatrixDegree

namespace Q494
open Polynomial

theorem jet50_inputs (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    let A := (franelA p).map (Int.castRingHom (ZMod p))
    let B := doubleLog p
    let W := A^2 + A * doubleTheta p B - B * doubleTheta p A
    let T := A * franelD X ^ ((p-1)/2)
    A.natDegree ≤ p-1 ∧ B.natDegree ≤ p-1 ∧
    W.natDegree ≤ 2*(p-1) ∧ T.natDegree ≤ 2*(p-1) := by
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
      (F*G).natDegree ≤ 2*(p-1) := by
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hf hg)
  refine ⟨hA, hB, ?_, hm hA ((hd _).trans (by omega))⟩
  unfold W
  rw [pow_two A]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (hm hB (ht A hA)))
  exact (natDegree_add_le _ _).trans (max_le (hm hA hA) (hm hA (ht B hB)))

theorem jet50_degree (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    let A := (franelA p).map (Int.castRingHom (ZMod p))
    let B := doubleLog p
    let W := A^2 + A * doubleTheta p B - B * doubleTheta p A
    let T := A * franelD X ^ ((p-1)/2)
    (W-T).natDegree ≤ 2*(p-1) ∧ (W+T).coeff 0 ≠ 0 := by
  intro A B W T
  have h := jet50_inputs p hp
  exact ⟨(natDegree_sub_le W T).trans (max_le h.2.2.1 h.2.2.2), (wm_degree p hp).2⟩

end Q494
