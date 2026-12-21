import Q494.Sun

namespace Q494

theorem curve50_weighted_input
    (h : ∀ (p : ℕ) [Fact p.Prime], 7 < p → WeightedJet p) :
    ∀ p : ℕ, p.Prime → 7 < p → WeightedJet p := by
  intro p hp hlarge
  letI : Fact p.Prime := ⟨hp⟩
  exact h p hlarge

/-- Supply both jet arguments of sun_from_correspondences from the same local data. -/
theorem curve50_jet_inputs
    (h : ∀ (p : ℕ) [Fact p.Prime], 7 < p → DoubleW p ∧ WeightedJet p) :
    (∀ p : ℕ, p.Prime → 7 < p → DoubleW p) ∧
    (∀ p : ℕ, p.Prime → 7 < p → WeightedJet p) := by
  constructor
  · intro p hp hlarge
    letI : Fact p.Prime := ⟨hp⟩
    exact (h p hlarge).1
  · apply curve50_weighted_input
    intro p hp hlarge
    letI : Fact p.Prime := hp
    exact (h p hlarge).2

end Q494
