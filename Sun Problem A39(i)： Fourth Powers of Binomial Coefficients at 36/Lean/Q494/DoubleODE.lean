import Q494.PBridge
import Q494.NoTripleRoot

namespace Q494
open Polynomial

theorem franel_double_nonzero (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (f : ℤ[X] →+* ZMod p) (ha : f X ≠ 0) (hd : f (franelD X) ≠ 0)
    (h0 : f (franelA p) = 0) (h1 : f (franelEuler (franelA p)) = 0) :
    f (franelEuler (franelEuler (franelA p))) ≠ 0 := by
  let m := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have ev (P : ℤ[X]) : (m P).eval (f X) = f P := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, eval_add, hP, hQ, map_add]
    | monomial n z =>
      rw [← C_mul_X_pow_eq_monomial, show C z = (z : ℤ[X]) by simp]
      simp [m]
  have eu (P : ℤ[X]) : X * derivative (m P) = m (franelEuler P) := by
    change X * derivative (P.map (Int.castRingHom (ZMod p))) =
      (X * derivative P).map (Int.castRingHom (ZMod p))
    rw [Polynomial.map_mul, map_X, derivative_map]
  have zero : m (franelL franelEuler X (franelA p)) = 0 := by
    ext k
    obtain ⟨z,hz⟩ := franelLA_dvd p (Fact.out : p.Prime) k
    simp [m, coeff_map, hz]
  have deg : (m (franelA p)).natDegree < p := by
    exact lt_of_le_of_lt (natDegree_map_le) ((franelA_degree p).trans_lt (by omega))
  have nz : m (franelA p) ≠ 0 := by
    intro h
    have hh := congrArg (fun P : (ZMod p)[X] => P.coeff 0) h
    simp [m, coeff_map, franelA_coeff, show 0 < p by omega, franelFourth] at hh
  rw [← ev] at hd h0 h1 ⊢
  refine no_triple_root p (f X) _ _ _ (m (franelD X))
    (m (2*X + 60*X^2)) (m (10*X + 188*X^2)) (m (18*X + 192*X^2))
    deg nz ha hd (eu _) (eu _) ?_ h0 h1
  rw [eu, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_add,
    ← sub_eq_zero, ← map_sub]
  convert zero using 2
  unfold franelD franelL
  ring

end Q494
