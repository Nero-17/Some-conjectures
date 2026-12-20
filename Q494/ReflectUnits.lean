import Q494.Defs

namespace Q494

theorem reflect_units (p : ℕ) (hp : p.Prime) (hlt : 7 < p) :
    (∀ i < p, 0 < i → IsUnit (i : ZMod (p^2))) ∧
    (36 : ZMod (p^2)) * (36 : ZMod (p^2))⁻¹ = 1 ∧
    ∃ Q : ZMod (p^2), (36 : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2)) * Q := by
  letI : Fact p.Prime := ⟨hp⟩
  have small (i : ℕ) (hi : i < p) (hpos : 0 < i) : i.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hi)).symm
  have h36 : Nat.Coprime 36 p := by
    change Nat.Coprime (6^2) p
    exact (small 6 (by omega) (by decide)).pow_left 2
  refine ⟨fun i hi hpos => ?_, ?_, ?_⟩
  · exact (ZMod.unitOfCoprime i ((small i hi hpos).pow_right 2)).isUnit
  · apply ZMod.mul_inv_of_unit
    have h : IsUnit ((36 : ℕ) : ZMod (p^2)) := (ZMod.unitOfCoprime 36 (h36.pow_right 2)).isUnit
    simpa using h
  · have hn : (36 : ZMod p) ≠ 0 := by
      have h : IsUnit ((36 : ℕ) : ZMod p) := (ZMod.unitOfCoprime 36 h36).isUnit
      simpa using h.ne_zero
    have hd : (p : ℤ) ∣ (36 : ℤ)^(p-1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one hn)
    obtain ⟨q, hq⟩ := hd
    refine ⟨q, ?_⟩
    have h := congrArg (fun x : ℤ => (x : ZMod (p^2))) hq
    dsimp only at h
    push_cast at h
    linear_combination h

end Q494

