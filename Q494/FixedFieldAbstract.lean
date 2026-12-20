import Mathlib

namespace Q494.Eta
open Polynomial IntermediateField

variable {L : Type*} [Field L] [Algebra ℂ L]

private theorem pair_linear (K : IntermediateField ℂ L) (a b : L)
    (hs : a+b ∈ K) (ht : a*b ∈ K) (P : Polynomial ℂ) :
    ∃ A B : L, A ∈ K ∧ B ∈ K ∧
      aeval a P = A+B*a ∧ aeval b P = A+B*b := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A, B, hA, hB, ha, hb⟩ := hp
    obtain ⟨D, E, hD, hE, hd, he⟩ := hq
    refine ⟨A+D, B+E, K.add_mem hA hD, K.add_mem hB hE, ?_, ?_⟩
    · rw [map_add, ha, hd]; ring
    · rw [map_add, hb, he]; ring
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      refine ⟨algebraMap ℂ L c, 0, K.algebraMap_mem c, K.zero_mem, ?_, ?_⟩ <;> simp
    | succ n ih =>
      obtain ⟨A, B, hA, hB, ha, hb⟩ := ih
      refine ⟨-(B*(a*b)), A+B*(a+b), K.neg_mem (K.mul_mem hB ht),
        K.add_mem hA (K.mul_mem hB hs), ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc, map_mul, ha, aeval_X]; ring
      · rw [pow_succ, ← mul_assoc, map_mul, hb, aeval_X]; ring

private theorem pair_norm (K : IntermediateField ℂ L) (a b : L)
    (hs : a+b ∈ K) (ht : a*b ∈ K) (P : Polynomial ℂ) :
    aeval a P * aeval b P ∈ K := by
  obtain ⟨A, B, hA, hB, ha, hb⟩ := pair_linear K a b hs ht P
  rw [ha, hb, show (A + B*a)*(A + B*b) = A^2 + A*B*(a+b) + B^2*(a*b) by ring]
  rw [pow_two, pow_two]
  exact K.add_mem (K.add_mem (K.mul_mem hA hA) (K.mul_mem (K.mul_mem hA hB) hs))
    (K.mul_mem (K.mul_mem hB hB) ht)

theorem invariant_quadratic_field [CharZero L] (K : IntermediateField ℂ L) (a F : L) (w : L ≃ₐ[ℂ] L)
    (hs : a + w a ∈ K) (ht : a * w a ∈ K) (hf : w F = F)
    (hr : F ∈ IntermediateField.adjoin ℂ {a}) : F ∈ K := by
  obtain ⟨P, Q, he⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ F).mp hr
  by_cases hq : aeval a Q = 0
  · rw [he, hq, div_zero]; exact K.zero_mem
  have hm (R : Polynomial ℂ) : w (aeval a R) = aeval (w a) R := by
    have hcomp : w.toAlgHom.comp (aeval a) = aeval (w a) := by
      ext
      simp
    exact DFunLike.congr_fun hcomp R
  have hw : aeval (w a) Q ≠ 0 := by rw [← hm]; exact (map_ne_zero_iff w w.injective).mpr hq
  have ha := (eq_div_iff hq).mp he
  have hb := congrArg w ha
  rw [map_mul, hf, hm, hm] at hb
  have hn := pair_norm K a (w a) hs ht (P+Q)
  have hu := pair_norm K a (w a) hs ht P
  have hv := pair_norm K a (w a) hs ht Q
  have hz := K.sub_mem (K.sub_mem hn hu) hv
  rw [map_add, map_add, ← ha, ← hb] at hz
  have h2 : (2 : L) ∈ K := by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  have hden : (2 : L) * (aeval a Q * aeval (w a) Q) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero hq hw)
  have hval := K.div_mem hz (K.mul_mem h2 hv)
  convert hval using 1
  apply (eq_div_iff hden).mpr
  ring

theorem invariant_h_u_X [CharZero L] (h u x F : L) (w₂ w₁₀ : L ≃ₐ[ℂ] L)
    (hd : h + 4 ≠ 0) (hn : u ≠ 0) (hu : u = h*(h+5)/(h+4))
    (hx : x = u + 6 + 25/u) (h₂ : w₂ h = -4*(h+5)/(h+4))
    (h₁₀ : w₁₀ u = 25/u) (hf₂ : w₂ F = F) (hf₁₀ : w₁₀ F = F)
    (hr : F ∈ IntermediateField.adjoin ℂ {h}) :
    F ∈ IntermediateField.adjoin ℂ {x} := by
  have hm : u ∈ IntermediateField.adjoin ℂ {u} := mem_adjoin_simple_self _ _
  have hfirst : F ∈ IntermediateField.adjoin ℂ {u} := by
    refine invariant_quadratic_field _ h F w₂ ?_ ?_ hf₂ hr
    · rw [show h + w₂ h = u - 5 by rw [hu, h₂]; field_simp; ring]
      exact sub_mem hm (by simpa using natCast_mem (IntermediateField.adjoin ℂ {u}) 5)
    · rw [show h * w₂ h = -(4*u) by rw [hu, h₂]; ring]
      exact neg_mem (mul_mem (by simpa using natCast_mem (IntermediateField.adjoin ℂ {u}) 4) hm)
  refine invariant_quadratic_field _ u F w₁₀ ?_ ?_ hf₁₀ hfirst
  · rw [show u + w₁₀ u = x - 6 by rw [hx, h₁₀]; ring]
    exact sub_mem (mem_adjoin_simple_self _ _)
      (by simpa using natCast_mem (IntermediateField.adjoin ℂ {x}) 6)
  · rw [h₁₀, mul_div_cancel₀ _ hn]
    simpa using natCast_mem (IntermediateField.adjoin ℂ {x}) 25

end Q494.Eta
