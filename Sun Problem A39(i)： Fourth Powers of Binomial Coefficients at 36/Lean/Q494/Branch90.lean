import Q494.SunOnto
import Q494.SunOrderFinal
import Q494.DigitTracePrincipal
import Q494.ModularPrincipalActual

namespace Q494.Modular
open Filter Function.Periodic UpperHalfPlane Q494.Eta
open scoped Topology

variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

/-- Plus-invariant functions regular away from the cusp, with a finite pole bound there. -/
def Branch90Regular (f : ℍ → ℂ) : Prop :=
  f ∈ modularPlus principalGroup ∧ ∃ (n : ℕ) (c : ℂ),
    Tendsto (fun z : ℍ => (qParam 1 (z : ℂ))^n * f z) atImInfty (𝓝 c)

theorem branch90_eval_iff (h : RouseWebb ModularForm.eta ord) (z w : ℍ) :
    (∀ f : {f : ℍ → ℂ // Branch90Regular f}, f.val z = f.val w) ↔
      actualX z = actualX w := by
  constructor
  · intro he
    have hx : Branch90Regular (fun y : ℍ => actualX y) := by
      refine ⟨principal_actual_mem h, 1, 1, ?_⟩
      simpa only [pow_one] using XCert.sunX_limit (fun y : ℍ => (y : ℂ)) digit_principal_q
    exact he ⟨_, hx⟩
  · intro he f
    obtain ⟨hf,n,c,hl⟩ := f.property
    obtain ⟨P,_,hp⟩ := digit_principal_of_limit f.val hf (principal_actual_mem h) n c hl
    rw [hp z, hp w, he]

/-- A point on the affine quotient is specified by its evaluations on regular functions. -/
theorem branch90_unique (h : RouseWebb ModularForm.eta ord) (a : ℂ) :
    ∃! e : {f : ℍ → ℂ // Branch90Regular f} → ℂ,
      ∃ z : ℍ, actualX z = a ∧ ∀ f, e f = f.val z := by
  obtain ⟨z,hz,hx⟩ := sun_onto h a
  let p : ℍ := ⟨z,hz⟩
  refine ⟨fun f => f.val p, ⟨p,hx,fun _ => rfl⟩, ?_⟩
  rintro e ⟨w,hw,he⟩
  funext f
  exact (he f).trans ((branch90_eval_iff h w p).mpr (hw.trans hx.symm) f)

theorem branch90_points (h : RouseWebb ModularForm.eta ord) :
    (∃ z : ℍ, actualX z = 16 ∧ sunT sunU z = 1 / 16 ∧
      analyticOrderAt (fun w => actualX w - 16) (z : ℂ) = 2) ∧
    (∃ z : ℍ, actualX z = -4 ∧ sunT sunU z = -1 / 4 ∧
      analyticOrderAt (fun w => actualX w - (-4)) (z : ℂ) = 2) := by
  obtain ⟨z,hz,hx⟩ := sun_onto h 16
  obtain ⟨w,hw,hy⟩ := sun_onto h (-4)
  refine ⟨⟨⟨z,hz⟩,hx,?_,sun_order_plus h hz hx⟩,
    ⟨⟨w,hw⟩,hy,?_,sun_order_minus h hw hy⟩⟩
  · change 1 / actualX z = 1 / 16
    rw [hx]
  · change 1 / actualX w = -1 / 4
    rw [hy]
    norm_num

end Q494.Modular
