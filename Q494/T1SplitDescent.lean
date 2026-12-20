import Q494.T1SplitCMJoin

namespace Q494.Modular
open Polynomial

private theorem cm_eval_map {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (P : R[X]) (u : R) : (P.map f).eval (f u) = f (P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, hp, hq, map_add]
  | monomial n a => simp [Polynomial.eval_monomial]

theorem split_from_descended_polynomial {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (S : Subring ℂ) (ρ : S) (hρ : (ρ : ℂ) = cmRadical)
    (P : S[X]) (T : S)
    (hp : P.map S.subtype =
      ∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10))))
    (hd : C ((p : S)^2) ∣ P - (X^(p+1) - C T * X^p))
    (ht : ∀ r : ZMod (p^2), r^2 = -30 → ∃ f : S →+* ZMod (p^2), f ρ = r ∧
      f T = (36 : ZMod (p^2))^(p-1) *
        (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff)) :
    ∃ t a, SplitHeckeInput p t a := by
  refine ⟨_, fun _ => 0, rfl, fun _ => dvd_zero _, ?_⟩
  intro g c x y χ hc he hl G hG r hr _
  obtain ⟨i,hi⟩ := cm_actual_root (Fact.out : p.Prime) h hc he hl H hh hs
  let u : S := (χ : S)*((g : S)*(x : S)^2 - (c : S)*(y : S)^2 + 2*(x : S)*(y : S)*ρ)
  have hu : S.subtype u = traceRoot p H (hecke p i) (cmRadical/10) := by
    rw [hi]
    have e : S.subtype ρ = cmRadical := hρ
    simp only [u, map_mul, map_add, map_sub, map_pow, map_intCast, map_ofNat, e]
  have hz : P.eval u = 0 := by
    apply (show Function.Injective S.subtype from fun _ _ e => Subtype.ext e)
    rw [map_zero, ← cm_eval_map, hp, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hu, sub_self]
  obtain ⟨f,hf,hT⟩ := ht r hr
  have hp2 : f ((p : S)^2) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hm := descended_polynomial_reduction f P T hp2 hd
  have hv : (P.map f).eval (f u) = 0 := by rw [cm_eval_map, hz, map_zero]
  rw [hm, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hT] at hv
  have hc' : (g : ZMod (p^2))*(c : ZMod (p^2)) = 30 := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun n : ℤ => (n : ZMod (p^2))) hc
  have hvu : f u = (χ : ZMod (p^2)) *
      ((G : ZMod (p^2))*(x : ZMod (p^2)) + (y : ZMod (p^2))*r)^2 *
      (↑(G⁻¹) : ZMod (p^2)) := by
    apply G.isUnit.mul_left_cancel
    rw [← mul_assoc, mul_comm (G : ZMod (p^2)) (_ * _), mul_assoc, Units.mul_inv, mul_one]
    simp only [u, map_mul, map_add, map_sub, map_pow, map_intCast, map_ofNat, hf, hG]
    linear_combination -(χ : ZMod (p^2))*(y : ZMod (p^2))^2*hr -
      (χ : ZMod (p^2))*(y : ZMod (p^2))^2*hc'
  rw [hvu] at hv
  simpa only [zero_mul, Finset.sum_const_zero, add_zero] using hv

end Q494.Modular
