import Q494.SchwarzModular
import Q494.SchwarzAnalyticBound
import Q494.ModularPrincipalPlus

namespace Q494
open PowerSeries Filter UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Topology MatrixGroups

set_option maxHeartbeats 2000000 in
theorem schwarz_plus {L : Type*} [Field L] [CharZero L]
    (G : Subgroup (GL (Fin 2) ℝ))
    (hG : (Gamma0 10 : Subgroup (GL (Fin 2) ℝ)) ≤ G)
    (hcusp : ∀ γ : SL(2, ℤ), γ ∉ Gamma0 10 →
      ∃ g ∈ G, Tendsto (fun z : ℍ => g • (γ • z)) atImInfty atImInfty)
    (f x : modularPlus G) (q₀ : ℍ → ℂ)
    (hq₀ : Tendsto q₀ atImInfty (𝓝 0)) (hnz : ∀ᶠ z in atImInfty, q₀ z ≠ 0)
    (r H : ℂ → ℂ) (ha : AnalyticAt ℂ r 0) (hb : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (hhq : ∀ᶠ z in atImInfty, q₀ z * x.val z = H (q₀ z))
    (hval : ∀ᶠ z in atImInfty, let t := (x.val z)⁻¹;
                               f.val z = (x.val z)^4 * ((t * franelD t)^2 *
                                 ((2/t^3 + deriv (deriv (deriv r)) t)/(1/t + deriv r t) -
                                 3/2*((-1/t^2 + deriv (deriv r) t)/(1/t + deriv r t))^2)))
    (ι : PowerSeries ℂ →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ a b, d (a*b)=d a*b+a*d b)
    (compat : ∀ g, schwarzTheta d (ι X) (ι g) = ι (schwarzEuler g))
    (l s : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (F R : PowerSeries ℂ) (hf : coeff 0 F = 1) (hr : coeff 0 R = 0)
    (hs : s^2 = franelD (ι X))
    (hparam : ι F * (ι X*s*d (l+ι R)) = 1)
    (q U V W Y : PowerSeries ℂ) (hq : q = X * U)
    (hu : U = V + 6*q + 25*q^2*W) (hv : V = 1 - 2*q + q^2*Y)
    (hlog : schwarzEuler U = U * schwarzEuler R)
    (cusp : SchwarzExpansion f x ι (ι X)
      (schwarzMob d (l+ι R) * (ι X * franelD (ι X))^2))
    (plus : SchwarzUniformizer f x ι (ι (C (1/16))+(ι X)^2))
    (minus : SchwarzUniformizer f x ι (ι (C (-1/4))+(ι X)^2))
    (infty : SchwarzUniformizer f x ι (((ι X)^4)⁻¹)) :
    (∀ n, coeff n F = (franelFourth n : ℂ)) ∧
    (∀ n, coeff n (F*R) = (franelG n : ℂ)) := by
  obtain ⟨J,hJ,he⟩ := schwarz_analytic_bound (f := f.val) hq₀ hnz H r hb h1 ha hhq hval
  exact schwarz_modular (modularPlus G) f x (modular_plus_constant G hG hcusp)
    hq₀ hnz J H hJ hb h1 he hhq ι hi d mul compat l s hl ht F R hf hr hs hparam
    q U V W Y hq hu hv hlog cusp plus minus infty

end Q494
