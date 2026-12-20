import Q494.Newton

open Polynomial
noncomputable section
namespace Q494.Puiseux67

variable {k : Type*} [Field k]

def candidate (x : k[X]) := x^3 - 12*x^2 - 18*x + 36

theorem candidate_shift (x : k[X]) :
    candidate x = (x-4)^3 - 66*(x-4) - 164 := by
  unfold candidate
  ring

theorem balance (y : k[X]) (h : Newton.phi X y = 0) :
    y^2 * (y-12) * (y-candidate X) =
      -((531*X^2 + 504*X + 432)*y^2 +
        (18*X^3 + 288*X^2 - 9568*X - 6912)*y + (X-12)^4) := by
  unfold candidate
  unfold Newton.phi at h
  linear_combination h

theorem unique_candidate (y : k[X]) (hd : 3 ≤ y.natDegree)
    (h : Newton.phi X y = 0) : y = candidate X := by
  have hy : y ≠ 0 := by
    intro hz
    simp [hz] at hd
  have ht : (y-12).natDegree = y.natDegree := by
    apply natDegree_sub_eq_left_of_natDegree_lt
    have hc : (12 : k[X]).natDegree ≤ 0 := by compute_degree!
    omega
  have hn : y-12 ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at ht
    omega
  by_contra he
  have hb := congrArg Polynomial.natDegree (balance y h)
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 hy) hn) (sub_ne_zero.mpr he),
      natDegree_mul (pow_ne_zero 2 hy) hn, natDegree_pow, ht, natDegree_neg] at hb
  have hu : ((531*X^2 + 504*X + 432)*y^2 +
        (18*X^3 + 288*X^2 - 9568*X - 6912)*y + (X-12)^4).natDegree ≤
        2 + 2*y.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
        swap
        · rw [natDegree_pow]
        compute_degree!
      · have hc : (18*X^3 + 288*X^2 - 9568*X - 6912 : k[X]).natDegree ≤ 3 := by
          compute_degree!
        exact natDegree_mul_le.trans (by omega)
    · have hc : ((X-12)^4 : k[X]).natDegree ≤ 4 := by compute_degree!
      omega
  omega

theorem exclude_candidate (h24 : (24 : k) ≠ 0) :
    Newton.phi (X : k[X]) (candidate X) ≠ 0 := by
  intro h
  have hh := congrArg (evalRingHom (0 : k)) h
  rw [Newton.map_phi, map_zero] at hh
  have hx : evalRingHom (0 : k) X = 0 := eval_X
  rw [hx] at hh
  have hc : evalRingHom (0 : k) (candidate X) = 36 := by
    simp [candidate]
  rw [hc] at hh
  have hz : (24 : k)^4 = 0 := by
    unfold Newton.phi at hh
    linear_combination hh
  exact pow_ne_zero 4 h24 hz

theorem no_polynomial_branch (h24 : (24 : k) ≠ 0) (y : k[X])
    (hd : 3 ≤ y.natDegree) (h : Newton.phi X y = 0) : False := by
  rw [unique_candidate y hd h] at h
  exact exclude_candidate h24 h

end Q494.Puiseux67


