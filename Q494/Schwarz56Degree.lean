import Q494.SchwarzAnalyticBound
import Q494.ModularPrincipal

namespace Q494
open Filter
open scoped Topology

theorem schwarz56_degree {α : Type*} [Nonempty α] {l : Filter α}
    {q x f : α → ℂ} (A : Subalgebra ℂ (α → ℂ))
    (hc : ∀ g ∈ A, Asymptotics.IsBigO l g (fun _ => (1 : ℂ)) → ∀ z w, g z = g w)
    (hfA : f ∈ A) (hxA : x ∈ A)
    (hq : Tendsto q l (𝓝 0)) (hnz : ∀ᶠ z in l, q z ≠ 0)
    (H r : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (hr : AnalyticAt ℂ r 0) (hx : ∀ᶠ z in l, q z * x z = H (q z))
    (hf : ∀ᶠ z in l, let t := (x z)⁻¹;
      f z = (x z)^4 * ((t * franelD t)^2 *
        ((2/t^3 + deriv (deriv (deriv r)) t)/(1/t + deriv r t) -
        3/2*((-1/t^2 + deriv (deriv r) t)/(1/t + deriv r t))^2))) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 4 ∧ ∀ z, f z = Q.eval (x z) := by
  obtain ⟨J,hJ,he⟩ := schwarz_analytic_bound hq hnz H r hH h1 hr hx hf
  exact principal_polynomial A hc hq hnz hfA hxA 4 J H hJ hH h1 he hx

end Q494
