import Mathlib

namespace Q494.Eta

/-- A finite-valued function on a full affine coordinate chart cannot have
a pole in a reduced rational presentation. -/
theorem chart_denominator {M : Type*} (X F : M → ℂ)
    (onto : Function.Surjective X) (P Q : Polynomial ℂ) (cop : IsCoprime P Q)
    (h : ∀ t, F t * Q.eval (X t) = P.eval (X t)) :
    (∀ x : ℂ, Q.eval x ≠ 0) ∧ ∀ t, F t = P.eval (X t) / Q.eval (X t) := by
  have hQ : ∀ x : ℂ, Q.eval x ≠ 0 := by
    intro x he
    obtain ⟨t, ht⟩ := onto x
    have hp := h t
    rw [ht, he, mul_zero] at hp
    obtain ⟨a,b,hab⟩ := cop
    have hv := congrArg (Polynomial.eval x) hab
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      ← hp, he, mul_zero, mul_zero, zero_add, Polynomial.eval_one] at hv
    exact zero_ne_one hv
  exact ⟨hQ, fun t => (eq_div_iff (hQ _)).mpr (h t)⟩

theorem chart_product {M : Type*} (X A B C D : M → ℂ) (onto : Function.Surjective X)
    (rational : ∀ y : ℂ, ∃ P Q : Polynomial ℂ, IsCoprime P Q ∧
      ∀ t, (y-A t)*(y-B t)*(y-C t)*(y-D t)*Q.eval (X t) = P.eval (X t)) :
    ∀ y : ℂ, ∃ P Q : Polynomial ℂ, (∀ x : ℂ, Q.eval x ≠ 0) ∧
      ∀ t, (y-A t)*(y-B t)*(y-C t)*(y-D t) = P.eval (X t)/Q.eval (X t) := by
  intro y
  obtain ⟨P,Q,hcop,he⟩ := rational y
  exact ⟨P,Q,chart_denominator X (fun t => (y-A t)*(y-B t)*(y-C t)*(y-D t))
    onto P Q hcop he⟩

end Q494.Eta
