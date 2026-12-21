import Q494.T1SplitJoin

namespace Q494.Modular
open Polynomial

theorem split50_eval_of_product {R ι : Type*} [CommRing R] [Fintype ι]
    (roots : ι → R) (i : ι) (P : Polynomial R)
    (he : (∏ j, (X - C (roots j))) = P) :
    P.eval (roots i) = 0 := by
  classical
  change evalRingHom (roots i) P = 0
  rw [← he, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem split50_root_equation {R ι : Type*} [CommRing R] [Fintype ι]
    (p : ℕ) (roots : ι → R) (i : ι) (T : R) (a : ℕ → R)
    (he : (∏ j, (X - C (roots j))) =
      X^(p+1) - C T * X^p + ∑ j ∈ Finset.range p, C (a j) * X^j) :
    roots i ^ (p+1) - T * roots i ^ p +
      ∑ j ∈ Finset.range p, a j * roots i ^ j = 0 := by
  have h := split50_eval_of_product roots i _ he
  change evalRingHom (roots i) _ = 0 at h
  rw [map_add, map_sum] at h
  simpa using h

end Q494.Modular
