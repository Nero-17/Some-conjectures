import Mathlib

namespace Q494
open Polynomial

variable {K : Type*} [Field K]

private theorem iterAdd (n : ℕ) (P Q : K[X]) :
    derivative^[n] (P + Q) = derivative^[n] P + derivative^[n] Q := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

private theorem iterProduct (a : K) (n : ℕ) (P Q : K[X])
    (h : ∀ m < n, (derivative^[m] Q).eval a = 0) :
    (derivative^[n] (P * Q)).eval a = P.eval a * (derivative^[n] Q).eval a := by
  induction n generalizing P Q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_mul, iterAdd, eval_add,
      ih (derivative P) Q (fun m hm => h m (by omega)), h n (by omega),
      mul_zero, zero_add, ih P (derivative Q) (by
        intro m hm
        simpa only [Function.iterate_succ_apply] using h (m+1) (by omega)),
      Function.iterate_succ_apply]

/-- The Euler system for A, B = θA and C = θ²A at an ordinary point. -/
theorem triple_root_iterates (a : K) (A B C D U V W : K[X])
    (ha : a ≠ 0) (hd : D.eval a ≠ 0)
    (hB : X * derivative A = B) (hC : X * derivative B = C)
    (ode : D * (X * derivative C) = U * A + V * B + W * C)
    (h0 : A.eval a = 0) (h1 : B.eval a = 0) (h2 : C.eval a = 0) :
    ∀ n : ℕ, (derivative^[n] A).eval a = 0 := by
  rw [← mul_assoc] at ode
  suffices all : ∀ n : ℕ, (derivative^[n] A).eval a = 0 ∧
      (derivative^[n] B).eval a = 0 ∧ (derivative^[n] C).eval a = 0 from
    fun n => (all n).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨h0, h1, h2⟩
    | succ n =>
      have step (P Q R : K[X]) (hp : P.eval a ≠ 0) (eq : P * derivative Q = R)
          (prev : ∀ m < n+1, (derivative^[m] Q).eval a = 0)
          (rhs : (derivative^[n] R).eval a = 0) :
          (derivative^[n+1] Q).eval a = 0 := by
        rw [← eq, iterProduct a n P (derivative Q) (by
          intro m hm
          simpa only [Function.iterate_succ_apply] using prev (m+1) (by omega))] at rhs
        rw [Function.iterate_succ_apply]
        exact (mul_eq_zero.mp rhs).resolve_left hp
      obtain ⟨an, bn, cn⟩ := ih n (by omega)
      refine ⟨step X A B (by simpa using ha) hB (fun m hm => (ih m hm).1) bn,
        step X B C (by simpa using ha) hC (fun m hm => (ih m hm).2.1) cn,
        step (D * X) C _ (by simpa only [eval_mul, eval_X] using mul_ne_zero hd ha)
          ode (fun m hm => (ih m hm).2.2) ?_⟩
      rw [iterAdd, iterAdd, eval_add, eval_add,
        iterProduct a n U A (fun m hm => (ih m (by omega)).1),
        iterProduct a n V B (fun m hm => (ih m (by omega)).2.1),
        iterProduct a n W C (fun m hm => (ih m (by omega)).2.2),
        an, bn, cn]
      simp

end Q494
