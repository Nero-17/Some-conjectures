import Q494.Invariant

namespace Q494

theorem double_symbol {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (a : ZMod p) (ha : 36*a = 1) :
    a ≠ 0 ∧ franelD a ≠ 0 ∧ (franelD a)^((p-1)/2) = (jacobiSym 2 p : ZMod p) := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hlt
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using hn 5 (by decide) (by omega)
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3^2 by ring]
    exact pow_ne_zero _ h3
  have hd : franelD a * 9^2 = 2 * 5^2 := by
    unfold franelD
    linear_combination (-144*a-31) * ha
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he, mul_zero] at ha
    exact zero_ne_one ha
  · intro he
    rw [he, zero_mul] at hd
    exact (mul_ne_zero h2 (pow_ne_zero _ h5)) hd.symm
  · have hf (x : ZMod p) (hx : x ≠ 0) : (x^2)^(p/2) = 1 := by
      rw [← pow_mul, show 2*(p/2) = p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    rw [show (p-1)/2 = p/2 by omega, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.eq_pow]
    push_cast
    have he := congrArg (fun x : ZMod p => x^(p/2)) hd
    simpa only [mul_pow, hf 9 h9, hf 5 h5, mul_one] using he

end Q494
