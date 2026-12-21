import Q494.SchwarzCompare
import Q494.SchwarzNorm
import Q494.SchwarzRatio
import Q494.SchwarzProduct
import Q494.SchwarzEmbed

namespace Q494
open PowerSeries

theorem schwarz_solve {L : Type*} [Field L] [CharZero L]
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (t s z v : L) (ht : d t=1) (ht0 : t ≠ 0)
    (hd : franelD t ≠ 0) (hs : s^2 = franelD t)
    (hv : v^2 * (t*s*d z) = 1)
    (parts : SchwarzParts t (d (d (d z))/d z-3/2*(d (d z)/d z)^2)
      ((1-0^2)/2) ((1-(1/2)^2)/2) ((1-(1/2)^2)/2) 4 ((1-(1/4)^2)/2)) :
    franelL (schwarzTheta d t) t (v^2) = 0 ∧
    franelL (schwarzTheta d t) t (v^2*z) = 0 := by
  obtain ⟨hz,hn⟩ := schwarz_norm d mul t s z v ht ht0 hs hd hv
  have h := schwarz_compare d mul t z ht ht0 hd parts
  obtain ⟨a,b⟩ := schwarz_ratio d mul (schwarzP t) (schwarzQ t) z v hz h hn
  rw [pow_two, mul_assoc v v z, franelL_schwarz d mul t ht ht0 hd,
    franelL_schwarz d mul t ht ht0 hd, schwarz_product d mul _ _ _ _ a a,
    schwarz_product d mul _ _ _ _ a b, mul_zero]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- Formal expansion at the cusp. The regular part R is log(q/t). -/
theorem schwarz_identify {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l s v : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (F R : PowerSeries K) (hf : coeff 0 F = 1) (hr : coeff 0 R = 0)
    (hs : s^2 = franelD (ι X)) (hv : v^2 = ι F)
    (hparam : ι F * (ι X*s*d (l+ι R)) = 1)
    (parts : SchwarzParts (ι X)
      (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2)
      ((1-0^2)/2) ((1-(1/2)^2)/2) ((1-(1/2)^2)/2) 4 ((1-(1/4)^2)/2)) :
    (∀ n, coeff n F = (franelFourth n : K)) ∧
    (∀ n, coeff n (F*R) = (franelG n : K)) := by
  have ht0 : ι X ≠ 0 := by intro e; simp [e] at hl
  have hn : s ≠ 0 := by intro e; simp [e] at hparam
  have hd : franelD (ι X) ≠ 0 := by rw [← hs]; exact pow_ne_zero _ hn
  obtain ⟨a,b⟩ := schwarz_solve d mul (ι X) s (l+ι R) v ht ht0 hd hs
    (by rw [hv]; exact hparam) parts
  rw [hv] at a b
  have leib : ∀ x y, schwarzTheta d (ι X) (x*y) =
      schwarzTheta d (ι X) x*y+x*schwarzTheta d (ι X) y := by
    intro x y
    simp only [schwarzTheta_apply, mul]
    ring
  obtain ⟨c,e⟩ := schwarz_embed ι hi (schwarzTheta d (ι X)) leib compat l hl
    F (F*R) a (by rw [map_mul, ← mul_add]; exact b)
  apply schwarz_powerSeries_unique F (F*R) hf _ c e
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply R, hr, mul_zero]

end Q494
