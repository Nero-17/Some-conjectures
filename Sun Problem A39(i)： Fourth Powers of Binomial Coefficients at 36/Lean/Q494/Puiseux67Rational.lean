import Q494.PhiInject

open Polynomial
noncomputable section
namespace Q494.Puiseux67

variable {k : Type*} [Field k]

theorem rational_is_polynomial (y : FractionRing k[X])
    (h : Newton.phi (algebraMap k[X] (FractionRing k[X]) X) y = 0) :
    ∃ P : k[X], algebraMap k[X] (FractionRing k[X]) P = y ∧ Newton.phi X P = 0 := by
  have hi : IsIntegral k[X] y := by
    refine ⟨PhiEisenstein.original k, PhiEisenstein.original_monic k, ?_⟩
    change eval₂RingHom (algebraMap k[X] (FractionRing k[X])) y
      (Newton.phi (C X) X) = 0
    rw [Newton.map_phi]
    change Newton.phi (eval₂ (algebraMap k[X] (FractionRing k[X])) y (C X)) (eval₂ (algebraMap k[X] (FractionRing k[X])) y X) = 0
    rw [eval₂_C, eval₂_X]
    exact h
  obtain ⟨P, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨P, hp, ?_⟩
  apply IsFractionRing.injective k[X] (FractionRing k[X])
  rw [Newton.map_phi, hp, map_zero]
  exact h

end Q494.Puiseux67

