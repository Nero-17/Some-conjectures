import Q494.SchwarzSolve
import Q494.SchwarzCusp
import Q494.SchwarzJet
import Q494.SchwarzSqrt
import Q494.SchwarzMap
import Q494.SchwarzEta

namespace Q494
open PowerSeries

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

set_option maxHeartbeats 1200000 in
theorem schwarz_clear_cusp
    (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (d : L →+ L) (mul : ∀ x y, d (x*y)=d x*y+x*d y)
    (compat : ∀ f, schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f))
    (l : L) (hl : ι X * d l = 1) (ht : d (ι X)=1)
    (R N : PowerSeries K) (hr : coeff 1 R = 4) (hz : d (l+ι R) ≠ 0)
    (hpoly : (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 = ι N) :
    coeff 0 N = 1/2 ∧ coeff 1 N = 4-12 := by
  have ht0 : ι X ≠ 0 := by intro e; simp [e] at hl
  have hH : ι (schwarzH R) = ι X * d (l+ι R) := by
    rw [schwarzH, map_add, map_one, ← compat, schwarzTheta_apply, map_add, mul_add, hl]
  have hC : ι (C (3/2 : K)) = 3/2 := by
    change (ι.comp C) (3/2 : K) = _
    rw [map_div₀, map_ofNat, map_ofNat]
  have h := schwarz_jet d mul (ι X) (l+ι R) ht ht0 hz
  dsimp only at h
  apply schwarz_cusp_coeff R N hr
  apply hi
  simp only [schwarzK, schwarzJ, map_sub, map_mul, map_pow, map_ofNat, ← compat,
    hH, hC, ← hpoly, franelD, map_one]
  simp only [map_sub] at h
  rw [← h]
  ring

set_option maxHeartbeats 1200000 in
theorem schwarz_bridge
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
    (P : Polynomial K)
    (hpoly : (d (d (d (l+ι R)))/d (l+ι R)-3/2*(d (d (l+ι R))/d (l+ι R))^2) *
      (ι X * franelD (ι X))^2 = ι (P : PowerSeries K))
    (hdeg : P.natDegree ≤ 4)
    (he : P.coeff 4 = (15/32)*64^2)
    (hp : P.eval (1/16) = (3/8)*((1/16)*(-12-128*(1/16)))^2)
    (hm : P.eval (-1/4) = (3/8)*((-1/4)*(-12-128*(-1/4)))^2) :
    (∀ n, coeff n F = (franelFourth n : K)) ∧
    (∀ n, coeff n (F*R) = (franelG n : K)) := by
  have ht0 : ι X ≠ 0 := by intro e; simp [e] at hl
  have hn : s ≠ 0 := by intro e; simp [e] at hparam
  have hd : franelD (ι X) ≠ 0 := by rw [← hs]; exact pow_ne_zero _ hn
  have hz : d (l+ι R) ≠ 0 := by intro e; simp [e] at hparam
  obtain ⟨v,hv2⟩ := schwarz_sqrt F hf
  obtain ⟨ha,hb⟩ := schwarz_clear_cusp ι hi d mul compat l hl ht R (P : PowerSeries K)
    (schwarz_eta_coeff q U V W Y R hq hu hv hlog) hz hpoly
  exact schwarz_identify ι hi d mul compat l s (ι v) hl ht F R hf hr hs
    (by rw [← map_pow, hv2]) hparam
    (schwarz_parts_of_map ι _ P ht0 hd hpoly hdeg ha hb he hp hm)

end Q494
