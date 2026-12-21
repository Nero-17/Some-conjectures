import Q494.SchwarzRational
import Q494.SchwarzCuspPole
import Q494.SchwarzBridge

namespace Q494
open PowerSeries

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Field L] [CharZero L]

set_option maxHeartbeats 1800000 in
theorem schwarz_final
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l s : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (F R : PowerSeries K) (hf : coeff 0 F = 1) (hr : coeff 0 R = 0)
    (hs : s^2 = franelD (ι X))
    (hparam : ι F * (ι X*s*d (l+ι R)) = 1)
    (q U V W Y : PowerSeries K) (hq : q = X * U)
    (hu : U = V + 6*q + 25*q^2*W) (hv : V = 1 - 2*q + q^2*Y)
    (hlog : schwarzEuler U = U * schwarzEuler R)
    (A B : Polynomial K) (hcop : IsCoprime A B) (hB : B ≠ 0)
    (rat : schwarzMob d (l+ι R) * (ι X * franelD (ι X))^2 *
      B.eval₂ (ι.comp C) (ι X) = A.eval₂ (ι.comp C) (ι X))
    (ordinary : ∀ a : K, a ≠ 0 → a ≠ 1/16 → a ≠ -1/4 →
      SchwarzRationalChart ι A B (ι (C a)+ι X))
    (plus : SchwarzRationalChart ι A B (ι (C (1/16))+(ι X)^2))
    (minus : SchwarzRationalChart ι A B (ι (C (-1/4))+(ι X)^2))
    (infty : SchwarzRationalChart ι A B (((ι X)^4)⁻¹)) :
    (∀ n, coeff n F = (franelFourth n : K)) ∧
    (∀ n, coeff n (F*R) = (franelG n : K)) := by
  have hz : d (l+ι R) ≠ 0 := by intro e; simp [e] at hparam
  have eq : schwarzMob d (l+ι R) =
      d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2 := by
    unfold schwarzMob
    ring
  have roots : ∀ a : K, B.eval a = 0 → A.eval a = 0 := by
    intro a hb
    by_cases h0 : a = 0
    · subst a
      obtain ⟨N,hN⟩ := schwarz_cusp_pole ι hi d mul compat l hl ht R hz
      refine schwarz_den_local ι hi A B 0 X N (by simp) ?_ hb
      rw [hN, ← eq]
      exact rat
    by_cases hp : a = 1/16
    · subst a
      exact schwarz_den_branch ι hi A B _ (by norm_num) plus hb
    by_cases hm : a = -1/4
    · subst a
      exact schwarz_den_branch ι hi A B _ (by norm_num) minus hb
    exact schwarz_den_ordinary ι hi A B a (ordinary a h0 hp hm) hb
  have unit := schwarz_den_unit A B hcop hB roots
  obtain ⟨P,hP⟩ := schwarz_den A B hcop hB roots
  have hpoly := schwarz_eval_cancel ι A B P unit hP (ι X) _ rat
  rw [eq, schwarz_eval_cusp] at hpoly
  obtain ⟨hdeg,he⟩ := schwarz_chart_infty ι hi P (infty.toChart P unit hP)
  exact schwarz_bridge ι hi d mul compat l s hl ht F R hf hr hs hparam q U V W Y
    hq hu hv hlog P hpoly hdeg he
    (schwarz_chart_finite ι hi P (1/16) (by norm_num) (plus.toChart P unit hP))
    (schwarz_chart_finite ι hi P (-1/4) (by norm_num) (minus.toChart P unit hP))

end Q494
