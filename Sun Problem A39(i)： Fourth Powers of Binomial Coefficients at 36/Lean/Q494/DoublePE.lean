import Q494.PEFinal

namespace Q494
open Polynomial

noncomputable def doubleEval {p : ℕ} (a : ZMod (p^2)) : ℤ[X] →+* ZMod (p^2) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) a

theorem doubleEval_X {p : ℕ} (a : ZMod (p^2)) : doubleEval a X = a := by
  change Polynomial.eval₂ (Int.castRingHom _) a X = a
  exact Polynomial.eval₂_X _ _

theorem doubleEval_franelE (p : ℕ) (hp : p.Prime) (a : ZMod (p^2)) :
    2*franelD a*doubleEval a (franelA p)*doubleEval a (franelEuler (franelEuler (franelA p))) -
      franelD a*(doubleEval a (franelEuler (franelA p)))^2 +
      doubleEval a (franelEuler (franelD X))*doubleEval a (franelA p)*
        doubleEval a (franelEuler (franelA p)) -
      4*(a+15*a^2)*(doubleEval a (franelA p))^2 = 0 := by
  have h : doubleEval a (franelE franelEuler X (franelA p)) = 0 := by
    change Polynomial.eval₂ (Int.castRingHom _) a (franelE franelEuler X (franelA p)) = 0
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    apply Finset.sum_eq_zero
    intro k _
    obtain ⟨z, hz⟩ := franelEA_dvd p hp k
    rw [hz]
    change ((((p : ℤ)^2 * z : ℤ) : ZMod (p^2)) * a^k) = 0
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self,
      zero_mul, zero_mul]
  simpa only [franelE, franelD, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat, doubleEval_X] using h

end Q494
