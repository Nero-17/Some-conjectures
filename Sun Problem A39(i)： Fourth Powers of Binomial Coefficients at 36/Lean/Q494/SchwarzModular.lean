import Q494.SchwarzDescent

namespace Q494
open PowerSeries Filter
open scoped Topology

set_option maxHeartbeats 1800000 in
theorem schwarz_modular {α L : Type*} [Nonempty α] [Field L] [CharZero L]
    {fil : Filter α} {q₀ : α → ℂ}
    (A : Subalgebra ℂ (α → ℂ)) (f x : A)
    (hc : ∀ g ∈ A, Asymptotics.IsBigO fil g (fun _ => (1 : ℂ)) → ∀ z w, g z = g w)
    (hq₀ : Tendsto q₀ fil (𝓝 0)) (hnz : ∀ᶠ z in fil, q₀ z ≠ 0)
    (J H : ℂ → ℂ) (ha : AnalyticAt ℂ J 0) (hb : AnalyticAt ℂ H 0) (h1 : H 0 = 1)
    (he : ∀ᶠ z in fil, q₀ z ^ 4 * f.val z = J (q₀ z))
    (hhq : ∀ᶠ z in fil, q₀ z * x.val z = H (q₀ z))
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
  obtain ⟨P,hdeg,hP⟩ := schwarz_descent A f x ι hc hq₀ hnz J H ha hb h1 he hhq
  have ht0 : ι X ≠ 0 := by intro h; simp [h] at hl
  have hpoly := hP (ι X) _ ht0 cusp
  have eq : schwarzMob d (l+ι R) =
      d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2 := by
    unfold schwarzMob
    ring
  rw [eq, schwarz_eval_cusp] at hpoly
  exact schwarz_bridge ι hi d mul compat l s hl ht F R hf hr hs hparam q U V W Y
    hq hu hv hlog P hpoly hdeg
    (schwarz_chart_infty ι hi P (infty.toChart P hP)).2
    (schwarz_chart_finite ι hi P (1/16) (by norm_num) (plus.toChart P hP))
    (schwarz_chart_finite ι hi P (-1/4) (by norm_num) (minus.toChart P hP))

end Q494
