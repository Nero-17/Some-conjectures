import Q494.PEuler
import Q494.PPoly
import Q494.Invariant

namespace Q494
open Polynomial

private theorem euler_bound {A : ℤ[X]} {n : ℕ} (h : A.natDegree ≤ n) :
    (franelEuler A).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [franelEuler_coeff, natDegree_le_iff_coeff_eq_zero.mp h k hk, mul_zero]

private theorem product_bound {A B : ℤ[X]} {n m : ℕ}
    (h : A.natDegree ≤ n) (g : B.natDegree ≤ m) :
    (A*B).natDegree ≤ n+m :=
  (natDegree_mul_le).trans (Nat.add_le_add h g)

theorem franelEA_degree (p : ℕ) (hp : p.Prime) :
    (franelE franelEuler X (franelA p)).natDegree ≤ 2*p := by
  have ha := franelA_degree p
  have hb := euler_bound ha
  have hc := euler_bound hb
  have hd : (franelD (X : ℤ[X])).natDegree ≤ 2 := by
    unfold franelD
    compute_degree!
  have ht : (4 * ((X : ℤ[X]) + 15*X^2)).natDegree ≤ 2 := by
    compute_degree!
  have h2 : (2 : ℤ[X]).natDegree ≤ 0 := by compute_degree!
  have hpos := hp.pos
  unfold franelE
  rw [pow_two (franelEuler (franelA p)), pow_two (franelA p)]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (product_bound (product_bound (product_bound h2 hd) ha) hc).trans (by omega)
      · exact (product_bound hd (product_bound hb hb)).trans (by omega)
    · exact (product_bound (product_bound (euler_bound hd) ha) hb).trans (by omega)
  · exact (product_bound ht (product_bound ha ha)).trans (by omega)

theorem franelEA_zero (p : ℕ) :
    (franelE franelEuler X (franelA p)).coeff 0 = 0 := by
  simp [franelE, pow_two, franelEuler_coeff]

end Q494
