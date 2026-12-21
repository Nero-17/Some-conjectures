import Mathlib.RingTheory.PowerSeries.Substitution

namespace Q494
open PowerSeries
variable {R : Type*} [CommRing R]

private theorem cuspTri (u : PowerSeries R) (hu : constantCoeff u = 1)
    (f : PowerSeries R) (n : ℕ) :
    coeff n (subst (X * u) f) =
      (∑ i ∈ Finset.range n, coeff i f * coeff n ((X * u)^i)) + coeff n f := by
  have ht : HasSubst (X * u) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' ht]
  simp only [smul_eq_mul]
  trans ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n ((X * u)^i)
  · apply finsum_eq_sum_of_support_subset
    intro i hi
    change i ∈ Finset.range (n + 1)
    rw [Finset.mem_range]
    by_contra hn
    change coeff i f * coeff n ((X * u)^i) ≠ 0 at hi
    apply hi
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  · rw [Finset.sum_range_succ]
    congr 1
    rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, hu, one_pow, mul_one]

private noncomputable def cuspInvCoeff (u : PowerSeries R) (n : ℕ) : R :=
  coeff n (X : PowerSeries R) - ∑ i ∈ Finset.range n,
    (if _h : i < n then cuspInvCoeff u i else 0) * coeff n ((X * u)^i)
termination_by n

theorem cuspInverse_exists (u : PowerSeries R) (hu : constantCoeff u = 1) :
    ∃ Q : PowerSeries R, constantCoeff Q = 0 ∧ subst Q (X * u) = X ∧
      subst (X * u) Q = X := by
  let Q := PowerSeries.mk (cuspInvCoeff u)
  have hQ : constantCoeff Q = 0 := by
    unfold Q
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    rw [cuspInvCoeff]
    simp
  have hleft : subst (X * u) Q = X := by
    ext n
    rw [cuspTri u hu]
    simp only [Q, PowerSeries.coeff_mk]
    conv => lhs; rhs; rw [cuspInvCoeff]
    have hs : (∑ i ∈ Finset.range n,
        (if _h : i < n then cuspInvCoeff u i else 0) * coeff n ((X * u)^i)) =
        ∑ i ∈ Finset.range n, cuspInvCoeff u i * coeff n ((X * u)^i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hs, add_comm, sub_add_cancel]
  have hinj : Function.Injective (fun f : PowerSeries R => subst (X * u) f) := by
    intro f g h
    change subst (X * u) f = subst (X * u) g at h
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he := congrArg (coeff n) h
      rw [cuspTri u hu, cuspTri u hu] at he
      have hs : (∑ i ∈ Finset.range n, coeff i f * coeff n ((X * u)^i)) =
          ∑ i ∈ Finset.range n, coeff i g * coeff n ((X * u)^i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i (Finset.mem_range.mp hi)]
      rw [hs] at he
      exact add_left_cancel he
  refine ⟨Q, hQ, hinj ?_, hleft⟩
  change subst (X * u) (subst Q (X * u)) = subst (X * u) X
  have ht : HasSubst (X * u) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hQ) ht,
    hleft, subst_X ht, ← map_algebraMap_eq_subst_X]
  ext n
  simp

end Q494
