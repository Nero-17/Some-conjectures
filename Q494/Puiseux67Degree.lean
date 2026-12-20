import Q494.Puiseux67Candidate
import Q494.Puiseux67Rational

open Polynomial
noncomputable section
namespace Q494.Puiseux67

variable {k : Type*} [Field k]

theorem root_degree (y : k[X]) (h : Newton.phi X y = 0) : 3 ≤ y.natDegree := by
  by_contra! hd
  have hc : (candidate (X : k[X])).natDegree = 3 := by
    unfold candidate
    compute_degree!
  have hs : (y - candidate X).natDegree = 3 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega : y.natDegree < (candidate X).natDegree), hc]
  have hu : ((531*X^2 + 504*X + 432)*y^2 +
        (18*X^3 + 288*X^2 - 9568*X - 6912)*y).natDegree ≤
        max (2 + 2*y.natDegree) (3 + y.natDegree) := by
    refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
    · refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · compute_degree!
      · rw [natDegree_pow]
    · refine natDegree_mul_le.trans (Nat.add_le_add ?_ (le_refl _))
      compute_degree!
  have hfour : ((X-12)^4 : k[X]).natDegree = 4 := by compute_degree!
  have hb := congrArg Polynomial.natDegree (balance y h)
  rw [natDegree_neg] at hb
  have ht : (12 : k[X]).natDegree ≤ 0 := by compute_degree!
  by_cases hz : y.natDegree = 0
  · rw [natDegree_add_eq_right_of_natDegree_lt (hu.trans_lt (by omega)), hfour] at hb
    have mulBound (a b : k[X]) : (a*b).natDegree ≤ a.natDegree + b.natDegree := natDegree_mul_le
    have hl := mulBound (y^2 * (y-12)) (y-candidate X)
    have hm := mulBound (y^2) (y-12)
    have hn := natDegree_sub_le y (12 : k[X])
    rw [natDegree_pow] at hm
    omega
  · have hy : y ≠ 0 := fun e => hz (by rw [e, natDegree_zero])
    have ht' : (y-12).natDegree = y.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by omega)
    have hn : y-12 ≠ 0 := fun e => hz (by rw [← ht', e, natDegree_zero])
    have he : y-candidate X ≠ 0 := by
      intro e
      simp [e] at hs
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 hy) hn) he,
      natDegree_mul (pow_ne_zero 2 hy) hn, natDegree_pow, ht', hs] at hb
    have hr := (natDegree_add_le _ _).trans (max_le_max hu hfour.le)
    omega

theorem no_rational_root (h24 : (24 : k) ≠ 0) (y : FractionRing k[X])
    (h : Newton.phi (algebraMap k[X] (FractionRing k[X]) X) y = 0) : False := by
  obtain ⟨P, _, hp⟩ := rational_is_polynomial y h
  exact no_polynomial_branch h24 P (root_degree P hp) hp

end Q494.Puiseux67

