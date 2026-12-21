import Q494.DoubleJoin

namespace Q494
open Polynomial

variable {K : Type*} [Field K]

private theorem generalRootAdd (n : ℕ) (P Q : K[X]) :
    derivative^[n] (P + Q) = derivative^[n] P + derivative^[n] Q := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

private theorem generalRootProduct (a : K) (n : ℕ) (P Q : K[X])
    (h : ∀ m < n, (derivative^[m] Q).eval a = 0) :
    (derivative^[n] (P * Q)).eval a = P.eval a * (derivative^[n] Q).eval a := by
  induction n generalizing P Q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_mul, generalRootAdd, eval_add,
      ih (derivative P) Q (fun m hm => h m (by omega)), h n (by omega),
      mul_zero, zero_add, ih P (derivative Q) (by
        intro m hm
        simpa only [Function.iterate_succ_apply] using h (m+1) (by omega)),
      Function.iterate_succ_apply]

private theorem generalRoot_aux (p : ℕ) [CharP K p] (A U V : K[X]) (a : K)
    (hd : A.natDegree < p) (hn : A ≠ 0) (ha : A.eval a = 0)
    (he : U * derivative A = V * A) : U.eval a = 0 := by
  by_contra hu
  apply hn
  apply derivative_zero_of_iterates p A a hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ha
    | succ n =>
      have h := congrArg (fun P : K[X] => (derivative^[n] P).eval a) he
      change (derivative^[n] (U * derivative A)).eval a =
        (derivative^[n] (V * A)).eval a at h
      rw [generalRootProduct a n U (derivative A) (by
        intro m hm
        simpa only [Function.iterate_succ_apply] using ih (m+1) (by omega)),
        generalRootProduct a n V A (fun m hm => ih m (by omega)),
        ih n (by omega), mul_zero] at h
      rw [Function.iterate_succ_apply]
      exact (mul_eq_zero.mp h).resolve_left hu

set_option maxHeartbeats 800000 in
theorem generalRoot90 (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : ZMod p →+* K) (hw : DoubleW p) (a : K)
    (ha : (((franelA p).map (Int.castRingHom (ZMod p))).map f).eval a = 0) :
    ((doubleLog p).map f).eval a = 0 := by
  let A := ((franelA p).map (Int.castRingHom (ZMod p))).map f
  let B := (doubleLog p).map f
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz : A.eval 0 = 1 := by
    simp [A, ← coeff_zero_eq_eval_zero, coeff_map, franelA_coeff, hp, franelFourth]
  have hn : A ≠ 0 := by
    intro h
    simp [h] at hz
  have hne : a ≠ 0 := by
    intro h
    change A.eval a = 0 at ha
    rw [h, hz] at ha
    exact one_ne_zero ha
  have hd : A.natDegree < p :=
    natDegree_map_le.trans_lt (natDegree_map_le.trans_lt ((franelA_degree p).trans_lt (by omega)))
  unfold DoubleW at hw
  have he := congrArg (fun P : (ZMod p)[X] => P.map f) hw
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at he
  change (A ^ 2 + A * ((doubleTheta p (doubleLog p)).map f) -
    B * ((doubleTheta p ((franelA p).map (Int.castRingHom (ZMod p)))).map f)) =
    A * (((franelD X : (ZMod p)[X]).map f) ^ ((p-1)/2)) at he
  have hm (P : (ZMod p)[X]) : (doubleTheta p P).map f = X * derivative (P.map f) := by
    change (X * derivative P).map f = _
    rw [Polynomial.map_mul, map_X, derivative_map]
  rw [hm, hm] at he
  have h := generalRoot_aux p A (B * X)
    (A + X * derivative B - (((franelD X : (ZMod p)[X]).map f) ^ ((p-1)/2))) a hd hn ha (by
      linear_combination -he)
  rw [eval_mul, eval_X] at h
  exact (mul_eq_zero.mp h).resolve_right hne

end Q494


