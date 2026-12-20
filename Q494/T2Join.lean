import Q494.T2Jacobi
import Q494.T2Transport
import Q494.SmallPrimes

namespace Q494

theorem bracket_from_wronskian {R : Type*} [CommRing R]
    (p A dA B dB chi : R) (hp : p^2 = 0) (h4 : IsUnit (4 : R))
    (hw : 4 * (4 * dA + A) = p * (4 * A + 4 * dB + B))
    (hs : (IsUnit A ∧ p * (A^2 + A*dB - B*dA) = p * A * chi) ∨
      (p * A = 0 ∧ p * B = 0 ∧ p * dB = p * chi)) :
    p * (4 * A + 4 * dB + B) = 4 * p * chi := by
  rcases hs with ⟨ha, hW⟩ | ⟨ha,hb,hd⟩
  · have hz : p * (4 * dA + A) = 0 := by
      apply h4.mul_right_cancel
      linear_combination p * hw + (4 * A + 4 * dB + B) * hp
    apply ha.mul_right_cancel
    linear_combination 4 * hW + B * hz
  · linear_combination 4 * ha + hb + 4 * hd

theorem t2_from_reflection_and_branches {p : ℕ} (hp : p.Prime) (h : 7 < p)
    (Q A dA B dB : ZMod (p^2))
    (hw : 4 * (4 * dA + A) = (p : ZMod (p^2)) * (4 * A + 4 * dB + B))
    (hs : (jacobiSym (-30) p = 1 ∧ IsUnit A ∧
        (p : ZMod (p^2)) * (A^2 + A*dB - B*dA) = (p : ZMod (p^2)) * A * (jacobiSym 2 p : ZMod (p^2))) ∨
      (jacobiSym (-30) p = -1 ∧ (p : ZMod (p^2)) * A = 0 ∧
        (p : ZMod (p^2)) * B = 0 ∧ (p : ZMod (p^2)) * dB =
          -(p : ZMod (p^2)) * (jacobiSym 2 p : ZMod (p^2))))
    (hr : (V p : ZMod (p^2)) = (1 + (p : ZMod (p^2)) * Q) *
      (-(4 * dA + A) + (p : ZMod (p^2)) * (4 * dB + B) + 4 * (p : ZMod (p^2)) * A) +
        4 * (p : ZMod (p^2)) * (jacobiSym 10 p : ZMod (p^2))) :
    (p : ℤ)^2 ∣ V p - (p : ℤ) * jacobiSym (p : ℤ) 15 *
      (3 + 4 * jacobiSym (-6) p) := by
  have hp2 : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcop : Nat.Coprime 4 (p^2) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm.pow_right 2
  have h4 : IsUnit (4 : ZMod (p^2)) := by
    simpa using (ZMod.unitOfCoprime 4 hcop).isUnit
  have hb : (p : ZMod (p^2)) * (4 * A + 4 * dB + B) =
      4 * (p : ZMod (p^2)) * (jacobiSym (p : ℤ) 15 : ZMod (p^2)) := by
    apply bracket_from_wronskian _ A dA B dB _ hp2 h4 hw
    rw [← t2_jacobi_neg_thirty_two hp h]
    rcases hs with ⟨hj,ha,he⟩ | ⟨hj,ha,hb,he⟩
    · rw [hj, one_mul]
      exact Or.inl ⟨ha,he⟩
    · rw [hj, neg_one_mul, Int.cast_neg, mul_neg]
      exact Or.inr ⟨ha,hb,by rw [he, neg_mul, mul_neg]⟩
  have hv := h4.mul_left_cancel (reflected_to_weighted (p : ZMod (p^2))
    Q A dA B dB (V p) (jacobiSym (p : ℤ) 15) (jacobiSym 10 p) hp2 hw hb hr)
  rw [t2_jacobi_ten hp h, Int.cast_mul] at hv
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hv]
  ring

end Q494
