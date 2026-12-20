import Q494.PhiLaurent

noncomputable section
namespace Q494.PhiEisenstein

def integralLaurentMap (p : ℕ) :
    LaurentSeries ℤ →+* LaurentSeries (ZMod (p^2)) where
  toFun s := s.map (Int.castRingHom (ZMod (p^2)))
  map_one' := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [HahnSeries.coeff_one, hi, Ne.symm hi]
  map_zero' := by
    ext i
    simp
  map_add' s t := by
    ext i
    simp
  map_mul' s t := by
    exact HahnSeries.map_mul (Int.castRingHom (ZMod (p^2))).toNonUnitalRingHom

variable {p : ℕ} [Fact p.Prime]

theorem integralLaurent_phi (p : ℕ) (x y : LaurentSeries ℤ)
    (hx : x.coeff (-1) = 1) (hr : Newton.phi x y = 0) :
    (integralLaurentMap p x).coeff (-1) = 1 ∧
    Newton.phi (integralLaurentMap p x) (integralLaurentMap p y) = 0 ∧
    (laurentReduction p (integralLaurentMap p x)).coeff (-1) = 1 ∧
    Newton.phi (laurentReduction p (integralLaurentMap p x))
      (laurentReduction p (integralLaurentMap p y)) = 0 := by
  have h1 : (integralLaurentMap p x).coeff (-1) = 1 := by
    change Int.castRingHom (ZMod (p^2)) (x.coeff (-1)) = 1
    rw [hx, map_one]
  have h2 : Newton.phi (integralLaurentMap p x) (integralLaurentMap p y) = 0 := by
    rw [← Newton.map_phi, hr, map_zero]
  refine ⟨h1, h2, ?_, ?_⟩
  · change reduceCoeff p ((integralLaurentMap p x).coeff (-1)) = 1
    rw [h1, map_one]
  · rw [← Newton.map_phi, h2, map_zero]

theorem integralLaurent_below_pole (p : ℕ) (x : LaurentSeries ℤ)
    (hx : ∀ i < (-1 : ℤ), x.coeff i = 0) (i : ℤ) (hi : i < -1) :
    (integralLaurentMap p x).coeff i = 0 ∧
    (laurentReduction p (integralLaurentMap p x)).coeff i = 0 := by
  have h : (integralLaurentMap p x).coeff i = 0 := by
    change Int.castRingHom (ZMod (p^2)) (x.coeff i) = 0
    rw [hx i hi, map_zero]
  refine ⟨h, ?_⟩
  change reduceCoeff p ((integralLaurentMap p x).coeff i) = 0
  rw [h, map_zero]

set_option maxHeartbeats 2000000 in
theorem integralLaurent_embedding (h : (49152 : ZMod p) ≠ 0)
    (x y : LaurentSeries ℤ) (hx : x.coeff (-1) = 1) (hr : Newton.phi x y = 0) :
    ∃ G : (Polynomial (Polynomial (ZMod (p^2))) ⧸ Ideal.span {integralPhi p}) →+*
        LaurentSeries (ZMod (p^2)),
      Function.Injective G ∧ ∀ P, G (Ideal.Quotient.mk _ P) =
        cuspEval HahnSeries.C (integralLaurentMap p x) (integralLaurentMap p y) P := by
  obtain ⟨h1,h2,_⟩ := integralLaurent_phi p x y hx hr
  exact laurent_quotient_embedding h _ _ h1 h2

end Q494.PhiEisenstein
end
