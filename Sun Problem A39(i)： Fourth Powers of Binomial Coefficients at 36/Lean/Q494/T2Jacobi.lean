import Mathlib

namespace Q494

theorem t2_jacobi_neg_fifteen {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    jacobiSym (-15) p = jacobiSym (p : ℤ) 15 := by
  have ho := hp.odd_of_ne_two (by omega)
  have hm := Nat.odd_iff.mp ho
  have hr := jacobiSym.quadratic_reciprocity_if (a := p) (b := 15) hm (by decide)
  rw [show (-15 : ℤ) = -1 * (15 : ℕ) by norm_num, jacobiSym.mul_left,
    jacobiSym.mod_right (-1) ho, ← hr]
  change jacobiSym (-1) (p % 4) * jacobiSym (15 : ℕ) p = _
  rcases Nat.odd_mod_four_iff.mp hm with h1 | h3
  · rw [h1, jacobiSym.one_right, one_mul, if_neg (by omega)]
  · rw [h3, if_pos (by omega)]
    have hn : jacobiSym (-1) 3 = -1 := by norm_num
    rw [hn, neg_one_mul]

theorem t2_jacobi_neg_thirty_two {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    jacobiSym (-30) p * jacobiSym 2 p = jacobiSym (p : ℤ) 15 := by
  have hc : (2 : ℤ).gcd p = 1 := by
    change Nat.Coprime 2 p
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  rw [← jacobiSym.mul_left, show (-30 : ℤ) * 2 = -15 * 2^2 by norm_num,
    jacobiSym.mul_left, jacobiSym.sq_one' hc, mul_one, t2_jacobi_neg_fifteen hp h]

theorem t2_jacobi_ten {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    jacobiSym 10 p = jacobiSym (p : ℤ) 15 * jacobiSym (-6) p := by
  have hc : (3 : ℤ).gcd p = 1 := by
    change Nat.Coprime 3 p
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  rw [← t2_jacobi_neg_fifteen hp h, ← jacobiSym.mul_left,
    show (-15 : ℤ) * -6 = 10 * 3^2 by norm_num, jacobiSym.mul_left,
    jacobiSym.sq_one' hc, mul_one]

end Q494
