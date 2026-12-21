import Q494.SchwarzClear
import Q494.SchwarzLocal
import Q494.SchwarzDegree
import Q494.SchwarzRegular

namespace Q494
open PowerSeries

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

/-- Local inverse in the uniformizer w, with t prescribed by the ramification index. -/
structure SchwarzChart (ι : PowerSeries K →+* L) (P : Polynomial K) (t : L) where
  D : L →+ L
  E : L →+ L
  mulD : ∀ x y, D (x*y) = D x*y+x*D y
  mulE : ∀ x y, E (x*y) = E x*y+x*E y
  compat : ∀ f, D (ι f) = ι (derivative K f)
  chain : ∀ x, D x = D t * E x
  Z : PowerSeries K
  regular : coeff 1 Z ≠ 0
  numerator : schwarzMob E (ι Z) * (t*(1-12*t-64*t^2))^2 = P.eval₂ (ι.comp C) t

set_option maxHeartbeats 1000000 in
theorem schwarz_chart_finite (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (P : Polynomial K) (a : K) (ha : 1-12*a-64*a^2 = 0)
    (c : SchwarzChart ι P (ι (C a)+(ι X)^2)) :
    P.eval a = 3/8*(a*(-12-128*a))^2 := by
  have hw : ι X ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero (hi (h.trans (map_zero ι).symm))
  have dw : c.D (ι X) = 1 := by rw [c.compat]; simp
  have da : c.D (ι (C a)) = 0 := by rw [c.compat]; simp
  have root : 1-12*ι (C a)-64*ι (C a)^2 = 0 := by
    simpa only [map_sub, map_one, map_ofNat, map_pow, map_mul, map_zero] using
      congrArg ι (congrArg (C : K →+* PowerSeries K) ha)
  obtain ⟨B,hB,hz⟩ := schwarz_regular ι c.D c.compat c.Z c.regular
  have he : c.E (ι c.Z) ≠ 0 := by
    intro h
    apply hz
    rw [c.chain (ι c.Z), h, mul_zero]
  have eq := schwarz_clear_two c.D c.E c.mulD c.mulE (ι (C a)) (ι X) (ι c.Z)
    (P.eval₂ (ι.comp C)) da dw hw he c.chain root c.numerator
  rw [hB] at eq
  apply schwarz_local_finite ι hi B P a
  dsimp only [RingHom.comp_apply]
  linear_combination -eq/2

set_option maxHeartbeats 1500000 in
theorem schwarz_chart_infty (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (P : Polynomial K) (c : SchwarzChart ι P (((ι X)^4)⁻¹)) :
    P.natDegree ≤ 4 ∧ P.coeff 4 = (15/32)*64^2 := by
  have hw : ι X ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero (hi (h.trans (map_zero ι).symm))
  have dw : c.D (ι X) = 1 := by rw [c.compat]; simp
  obtain ⟨B,hB,hz⟩ := schwarz_regular ι c.D c.compat c.Z c.regular
  have he : c.E (ι c.Z) ≠ 0 := by
    intro h
    apply hz
    rw [c.chain (ι c.Z), h, mul_zero]
  have eq := schwarz_clear_neg_four c.D c.E c.mulD c.mulE (ι X) (ι c.Z)
    (P.eval₂ (ι.comp C)) dw hw he c.chain c.numerator
  rw [hB] at eq
  have hdeg : P.natDegree ≤ 4 := by
    apply schwarz_degree P ι hi
      (C (1/32 : K) * ((2*(X^2*B)+15)*(X^8-12*X^4-64)^2))
    have hC : ι (C (1/32 : K)) = 1/32 := by
      change (ι.comp C) (1/32 : K) = _
      rw [map_div₀, map_one, map_ofNat]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hC]
    linear_combination eq/32
  refine ⟨hdeg, schwarz_local_infty ι hi B P hdeg ?_⟩
  dsimp only
  linear_combination -eq/2

end Q494
