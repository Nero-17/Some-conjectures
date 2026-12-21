import Q494.T2Transport

namespace Q494

theorem reflect_outer (p : ℕ) :
    (∑ n ∈ Finset.range p,
      (-(4 * (n : ZMod (p^2)) + 1) * (franelCoeff (p^2) n - (p : ZMod (p^2)) * logCoeff (p^2) n)
        + 4 * (p : ZMod (p^2)) * franelCoeff (p^2) n
        + 4 * (p : ZMod (p^2)) * ((-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))))
        * ((36 : ZMod (p^2))⁻¹)^n) =
      -(4 * franelJet (p^2) p 1 franelCoeff + franelJet (p^2) p 0 franelCoeff)
        + (p : ZMod (p^2)) * (4 * franelJet (p^2) p 1 logCoeff + franelJet (p^2) p 0 logCoeff)
        + 4 * (p : ZMod (p^2)) * franelJet (p^2) p 0 franelCoeff
        + 4 * (p : ZMod (p^2)) * (∑ n ∈ Finset.range p,
          ((-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))) * ((36 : ZMod (p^2))⁻¹)^n) := by
  simp only [franelJet, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

end Q494


