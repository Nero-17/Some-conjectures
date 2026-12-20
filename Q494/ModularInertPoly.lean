import Q494.T1Inert

namespace Q494.Modular

open Polynomial

theorem inert_map_prod31 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Option (ZMod 31) → R) (A : S)
    (h : ∀ i, f (z i) = A) :
    Polynomial.map f (∏ i, (X - C (z i))) = (X - C A) ^ 32 := by
  change (Polynomial.mapRingHom f) (∏ i, (X - C (z i))) = _
  rw [map_prod]
  have he : ∀ i, (Polynomial.mapRingHom f) (X - C (z i)) = X - C A := by
    intro i
    change Polynomial.map f (X - C (z i)) = _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_option, ZMod.card]

section
variable {K : Type*} [Field K] {p : ℕ} [hprime : Fact p.Prime] [hchar : CharP K p]
include hprime hchar

theorem inert_factors31 (hn : (31 : K) ≠ 0) :
    (31 : K) ^ (p - 1) = 1 ∧ ((31 : K) ^ (p - 1))⁻¹ = 1 := by
  have h31 : (31 : K) ^ p = 31 := by
    change frobenius K p (31 : K) = _
    simp only [map_ofNat]
  have h : (31 : K) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, Nat.sub_add_cancel hprime.out.pos, h31, one_mul]
  exact ⟨h, by rw [h, inv_one]⟩

theorem inert_cusp_prod31 {R : Type*} [CommRing R] (f : R →+* K)
    (z : Option (ZMod 31) → R) (A : K) (hn : (31 : K) ≠ 0)
    (hinfty : f (z none) = (31 : K) ^ (p - 1) * A)
    (h : ∀ j, f (z (some j)) = ((31 : K) ^ (p - 1))⁻¹ * A) :
    Polynomial.map f (∏ i, (X - C (z i))) = (X - C A) ^ 32 := by
  obtain ⟨hp, hm⟩ := inert_factors31 (p := p) hn
  apply inert_map_prod31
  intro i; cases i with
  | none => rw [hinfty, hp, one_mul]
  | some j => rw [h, hm, one_mul]



theorem inert_vanish31 (hp : 7 < p) {r A A₀ : K} (hs : r ^ 2 = -30)
    (hf : r ^ p = -r) (hA : A₀ = A) (roots : Option (ZMod 31) → K)
    (hi : roots (some 28) = (31 : K) ^ (p - 1) / (1 + r) ^ (2 * (p - 1)) * A₀)
    (hpoly : (∏ j, (X - C (roots j))) = (X - C A) ^ 32) : A = 0 := by
  have h := congrArg (Polynomial.evalRingHom (roots (some 28))) hpoly
  rw [map_prod, map_pow, map_sub] at h
  have hz : (∏ j, (Polynomial.evalRingHom (roots (some 28)))
      (X - C (roots j))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (some 28))
    simp
  rw [hz] at h
  have hroot : roots (some 28) = A := by
    apply sub_eq_zero.mp
    by_contra hne
    apply pow_ne_zero 32 hne
    simpa using h.symm
  obtain ⟨he, hne⟩ := inert_prefactor hp hs hf
  rw [hi, he, hA] at hroot
  by_contra hnonzero
  apply hne
  exact mul_right_cancel₀ hnonzero (hroot.trans (one_mul A).symm)

end
end Q494.Modular

