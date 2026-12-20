import Q494.EtaActualLimit
import Q494.EtaErrorMem
import Q494.EtaCMFinal

open UpperHalfPlane Filter
namespace Q494.Eta

theorem actual_product (A : Subalgebra ℂ (ℍ → ℂ))
    (hc : ∀ f ∈ A, Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ)) →
      ∀ z w, f z = f w)
    (hx : (fun z : ℍ => actualX (z : ℂ)) ∈ A)
    (hp : ∀ y : ℂ, (fun z : ℍ =>
      (y-actualX (3*(z : ℂ)))*(y-actualX ((z : ℂ)/3))*
      (y-actualX (((z : ℂ)+1)/3))*(y-actualX (((z : ℂ)+2)/3))) ∈ A)
    (τ : ℂ) (ht : 0 < τ.im) (y : ℂ) :
    (y-actualX (3*τ))*(y-actualX (τ/3))*
      (y-actualX ((τ+1)/3))*(y-actualX ((τ+2)/3)) =
      Newton.phi (actualX τ) y :=
  product_of_vanishing A hc (fun y => phiError_mem A hx y (hp y)) actual_limit τ ht y

theorem actual_cm (A : Subalgebra ℂ (ℍ → ℂ))
    (hc : ∀ f ∈ A, Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ)) →
      ∀ z w, f z = f w)
    (hx : (fun z : ℍ => actualX (z : ℂ)) ∈ A)
    (hp : ∀ y : ℂ, (fun z : ℍ =>
      (y-actualX (3*(z : ℂ)))*(y-actualX ((z : ℂ)/3))*
      (y-actualX (((z : ℂ)+1)/3))*(y-actualX (((z : ℂ)+2)/3))) ∈ A) :
    actualX cmTau = 36 ∧ 1 / actualX cmTau = 1 / 36 :=
  cm_from_modular_equation (actual_product A hc hx hp cmTau cmTau_im_pos)

end Q494.Eta
