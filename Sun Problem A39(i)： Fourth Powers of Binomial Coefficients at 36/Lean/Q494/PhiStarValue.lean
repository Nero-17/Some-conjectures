import Q494.PhiStar

namespace Q494.PhiEisenstein

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem star_fermat (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    ∃ Q : ZMod (p^2), diagonalLocal p (localStar p hp (localX p)) =
      36 + 36*(p : ZMod (p^2))*Q := by
  have hprime : p.Prime := Fact.out
  have hc : Nat.Coprime 6 p :=
    (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hu : IsUnit ((6 : ℕ) : ZMod p) := (ZMod.unitOfCoprime 6 hc).isUnit
  have h36 : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = ((6 : ℕ) : ZMod p)^2 by norm_num]
    exact pow_ne_zero _ hu.ne_zero
  have hd : (p : ℤ) ∣ (36 : ℤ)^(p-1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one h36)
  obtain ⟨q, hq⟩ := hd
  have he : (36 : ZMod (p^2))^(p-1) - 1 = (p : ZMod (p^2)) * q := by
    have e := congrArg (fun z : ℤ => (z : ZMod (p^2))) hq
    dsimp only at e
    push_cast at e
    exact e
  refine ⟨q, ?_⟩
  rw [localStar_X, map_pow, diagonalLocal_X,
    show (36 : ZMod (p^2))^p = 36^(p-1)*36 by
      rw [← pow_succ, Nat.sub_add_cancel hprime.pos]]
  linear_combination 36 * he

theorem star_y_dvd (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    (p : ZMod (p^2)) ∣ diagonalLocal p (localStar p hp (localY p)) - 36 := by
  obtain ⟨q, hq⟩ := star_fermat p hp
  rw [localStar_X, map_pow, diagonalLocal_X] at hq
  obtain ⟨c, hc⟩ := localStar_Y p hp
  have he := congrArg (diagonalLocal p) hc
  rw [map_sub, map_pow, diagonalLocal_Y, map_mul, map_natCast] at he
  refine ⟨diagonalLocal p c + 36*q, ?_⟩
  linear_combination he + hq

end Q494.PhiEisenstein
