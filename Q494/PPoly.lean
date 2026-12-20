import Q494.PRecurrence

namespace Q494

open Polynomial

noncomputable def franelA (p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range p, monomial j (franelFourth j)

theorem franelA_coeff (p k : ℕ) :
    (franelA p).coeff k = if k < p then franelFourth k else 0 := by
  unfold franelA
  change (Polynomial.lcoeff ℤ k) (∑ j ∈ Finset.range p, monomial j (franelFourth j)) = _
  rw [map_sum]
  change (∑ j ∈ Finset.range p, (monomial j (franelFourth j)).coeff k) = _
  simp [coeff_monomial, Finset.mem_range]

theorem franelA_degree (p : ℕ) : (franelA p).natDegree ≤ p-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [franelA_coeff, if_neg (show ¬ k < p by omega)]

end Q494
