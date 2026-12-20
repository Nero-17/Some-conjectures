import Q494.EtaInvolution
import Q494.EtaHorner

namespace Q494.Eta
open Polynomial

variable {M : Type*}

/-- A rational presentation regular at every point of the specified parameter space. -/
def RegularQuotient (x F : M → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, ∀ t, F t * Q.eval (x t) = P.eval (x t) ∧ Q.eval (x t) ≠ 0

private theorem quadratic_linear (S T P : Polynomial ℂ) :
    ∃ A B : Polynomial ℂ, ∀ z w : ℂ, w^2 = S.eval z * w - T.eval z →
      P.eval w = A.eval z + B.eval z * w := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨D, E, k⟩ := hq
    refine ⟨A+D, B+E, fun z w hw => ?_⟩
    rw [eval_add, h z w hw, k z w hw, eval_add, eval_add]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      refine ⟨C a, 0, ?_⟩
      intros
      simp
    | succ n ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨-(B*T), A+B*S, fun z w hw => ?_⟩
      rw [pow_succ, ← mul_assoc, eval_mul, h z w hw, eval_X, eval_neg, eval_mul,
        eval_add, eval_mul]
      linear_combination B.eval z * hw

private theorem quadratic_norm (S T P : Polynomial ℂ) :
    ∃ N : Polynomial ℂ, ∀ z a b : ℂ, a+b = S.eval z → a*b = T.eval z →
      N.eval z = P.eval a * P.eval b := by
  obtain ⟨A, B, h⟩ := quadratic_linear S T P
  refine ⟨A^2 + A*B*S + B^2*T, fun z a b hs ht => ?_⟩
  have ha : a^2 = S.eval z*a - T.eval z := by rw [← hs, ← ht]; ring
  have hb : b^2 = S.eval z*b - T.eval z := by rw [← hs, ← ht]; ring
  rw [h z a ha, h z b hb]
  simp only [eval_add, eval_mul, eval_pow, ← hs, ← ht]
  ring

theorem quadratic_descent (a z F : M → ℂ) (w : M → M) (S T : Polynomial ℂ)
    (hs : ∀ t, a t + a (w t) = S.eval (z t))
    (ht : ∀ t, a t * a (w t) = T.eval (z t))
    (hf : ∀ t, F (w t) = F t) (hr : RegularQuotient a F) : RegularQuotient z F := by
  obtain ⟨P, Q, h⟩ := hr
  obtain ⟨N, hn⟩ := quadratic_norm S T (P+Q)
  obtain ⟨U, hu⟩ := quadratic_norm S T P
  obtain ⟨V, hv⟩ := quadratic_norm S T Q
  refine ⟨N-U-V, C 2 * V, fun t => ?_⟩
  obtain ⟨ha, ha'⟩ := h t
  obtain ⟨hb, hb'⟩ := h (w t)
  rw [hf] at hb
  rw [eval_mul, eval_C, hv _ _ _ (hs t) (ht t)]
  refine ⟨?_, mul_ne_zero (by norm_num) (mul_ne_zero ha' hb')⟩
  rw [eval_sub, eval_sub, hn _ _ _ (hs t) (ht t), hu _ _ _ (hs t) (ht t),
    hv _ _ _ (hs t) (ht t), eval_add, eval_add, ← ha, ← hb]
  ring

theorem fixedField_regular (h u x F : M → ℂ) (w₂ w₁₀ : M → M)
    (hd : ∀ t, h t + 4 ≠ 0) (hn : ∀ t, u t ≠ 0)
    (hu : ∀ t, u t = uOfH (h t)) (hx : ∀ t, x t = xOfU (u t))
    (h₂ : ∀ t, h (w₂ t) = wTwo (h t)) (h₁₀ : ∀ t, u (w₁₀ t) = 25 / u t)
    (f₂ : ∀ t, F (w₂ t) = F t) (f₁₀ : ∀ t, F (w₁₀ t) = F t)
    (hr : RegularQuotient h F) : RegularQuotient x F := by
  have hfirst : RegularQuotient u F := by
    refine quadratic_descent h u F w₂ (X - C 5) (C (-4) * X) ?_ ?_ f₂ hr
    · intro t
      rw [h₂, hu, eval_sub, eval_X, eval_C]
      unfold uOfH wTwo
      field_simp [hd t]
      <;> ring
    · intro t
      rw [h₂, hu, eval_mul, eval_X, eval_C]
      unfold uOfH wTwo
      ring
  refine quadratic_descent u x F w₁₀ (X - C 6) (C 25) ?_ ?_ f₁₀ hfirst
  · intro t
    rw [h₁₀, hx, eval_sub, eval_X, eval_C, xOfU]
    ring
  · intro t
    rw [h₁₀, eval_C, mul_div_cancel₀ _ (hn t)]

theorem fixedField_descent (h u x F : M → ℂ) (w₂ w₁₀ : M → M)
    (hd : ∀ t, h t + 4 ≠ 0) (hn : ∀ t, u t ≠ 0)
    (hu : ∀ t, u t = uOfH (h t)) (hx : ∀ t, x t = xOfU (u t))
    (h₂ : ∀ t, h (w₂ t) = wTwo (h t)) (h₁₀ : ∀ t, u (w₁₀ t) = 25 / u t)
    (f₂ : ∀ t, F (w₂ t) = F t) (f₁₀ : ∀ t, F (w₁₀ t) = F t)
    (hr : RegularQuotient h F) (onto : Function.Surjective x) :
    ∃ P Q : Polynomial ℂ, IsCoprime P Q ∧ ∀ t, F t * Q.eval (x t) = P.eval (x t) := by
  obtain ⟨P, Q, hPQ⟩ := fixedField_regular h u x F w₂ w₁₀ hd hn hu hx h₂ h₁₀ f₂ f₁₀ hr
  have hnQ (z : ℂ) : Q.eval z ≠ 0 := by
    obtain ⟨t, rfl⟩ := onto z
    exact (hPQ t).2
  obtain ⟨G, _, hg⟩ := quotient_polynomial P Q hnQ
  refine ⟨G, 1, ⟨0, 1, by simp⟩, fun t => ?_⟩
  rw [eval_one, mul_one, ← hg, ← (hPQ t).1, mul_div_cancel_right₀ _ (hnQ _)]

end Q494.Eta
