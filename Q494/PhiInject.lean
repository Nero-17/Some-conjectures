import Q494.PhiEisenstein

open Polynomial

noncomputable section
namespace Q494.PhiEisenstein

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Simultaneous substitution of the two cusp coordinates. -/
def substitute (k : Type*) [Field k] [Algebra k L] (x y : L) : k[X][X] →+* L :=
  eval₂RingHom (aeval x : k[X] →ₐ[k] L).toRingHom y

theorem substitute_original (x y : L) :
    substitute k x y (original k) = Newton.phi x y := by
  rw [original, Newton.map_phi]
  have hx : substitute k x y (C X) = x := by
    change eval₂ (aeval x : k[X] →ₐ[k] L).toRingHom y (C X) = x
    rw [eval₂_C]
    exact aeval_X _
  have hy : substitute k x y X = y := by
    change eval₂ (aeval x : k[X] →ₐ[k] L).toRingHom y X = y
    exact eval₂_X _ _
  rw [hx, hy]

theorem original_monic (k : Type*) [Field k] : (original k).Monic := by
  have hm := (shifted_monic k).leadingCoeff
  rw [shifted, leadingCoeff_taylor] at hm
  exact hm

theorem original_degree (k : Type*) [Field k] : (original k).natDegree = 4 := by
  simpa only [shifted, natDegree_taylor] using degree_four k

set_option maxHeartbeats 1500000 in
theorem remainder_eq_zero (h : (49152 : k) ≠ 0) {x y : L}
    (hx : Transcendental k x) (hxy : Newton.phi x y = 0)
    {P : k[X][X]} (hd : P.natDegree < 4) (he : substitute k x y P = 0) : P = 0 := by
  let f : k[X] →+* L := (aeval x : k[X] →ₐ[k] L).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp hx
  let i := algebraMap k[X] (FractionRing k[X])
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let g : FractionRing k[X] →+* L := IsFractionRing.lift hf
  have hg : g.comp i = f := by
    apply RingHom.ext
    intro a
    exact IsFractionRing.lift_algebraMap hf a
  let F := eval₂RingHom g y
  have compat (Q : k[X][X]) : F (Q.map i) = substitute k x y Q := by
    change (Q.map i).eval₂ g y = Q.eval₂ f y
    rw [eval₂_map, hg]
  have hir : Irreducible ((original k).map i) :=
    ((original_monic k).irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing k[X])).mp (original_irreducible k h)
  rcases hir.isCoprime_or_dvd (P.map i) with hc | hv
  · obtain ⟨a, b, hab⟩ := hc
    have hz := congrArg F hab
    rw [map_add, map_mul, map_mul, compat, compat, substitute_original, hxy, he,
      mul_zero, mul_zero, add_zero, map_one] at hz
    exact (zero_ne_one hz).elim
  · by_contra hn
    have hne : P.map i ≠ 0 := by
      intro hz
      apply hn
      apply Polynomial.map_injective i hi
      rw [hz, Polynomial.map_zero]
    have hle := natDegree_le_of_dvd hv hne
    rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
      original_degree] at hle
    exact (not_le_of_gt hd) hle

theorem substitute_injective_on_remainders (h : (49152 : k) ≠ 0) {x y : L}
    (hx : Transcendental k x) (hxy : Newton.phi x y = 0) :
    Set.InjOn (substitute k x y) {P : k[X][X] | P.natDegree < 4} := by
  intro P hp Q hq he
  apply sub_eq_zero.mp
  apply remainder_eq_zero h hx hxy
  · exact lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hp hq)
  · rw [map_sub, he, sub_self]

end Q494.PhiEisenstein
