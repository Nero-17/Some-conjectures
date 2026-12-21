import Q494.Trace50Rational
import Q494.Trace50Points
import Q494.SchwarzReverseValues

namespace Q494
open UpperHalfPlane Modular Eta Filter Function.Periodic
open scoped Topology

theorem schwarz56_join {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {c : ℂ}
    (hl : Tendsto (fun z : ℍ => (qParam 1 (z : ℂ))^4 * schwarzActual actualX (z : ℂ))
      atImInfty (𝓝 c)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧ P.coeff 4 = (15/32)*64^2 ∧
      P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2 ∧
      P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2 ∧
      ∀ z : ℍ, actualX (z : ℂ) ≠ 0 →
        schwarzActual actualX (z : ℂ) =
          actualX (z : ℂ)^4 * P.eval ((actualX (z : ℂ))⁻¹) := by
  obtain ⟨Q,hd,hq⟩ := trace50_rational h hl
  obtain ⟨h0,hp,hm⟩ := trace50_point_values h Q (fun z hz => hq ⟨z,hz⟩)
  obtain ⟨P,hdeg,he,hplus,hminus,hr⟩ :=
    schwarz_reverse_values (RingHom.id ℂ) Q hd h0 hp hm
  refine ⟨P,hdeg,he,hplus,hminus,?_⟩
  intro z hz
  have ht : P.eval ((actualX (z : ℂ))⁻¹) =
      ((actualX (z : ℂ))⁻¹)^4 * Q.eval (((actualX (z : ℂ))⁻¹)⁻¹) :=
    hr _ (inv_ne_zero hz)
  rw [hq z, ht, inv_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

end Q494
