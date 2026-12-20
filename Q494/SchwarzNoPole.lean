import Q494.SchwarzClear
import Mathlib.RingTheory.PowerSeries.Basic

namespace Q494
open PowerSeries

theorem schwarz_no_pole {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : PowerSeries K →+* L) (_hi : Function.Injective ι)
    (D E : L →+ L) (mulD : ∀ x y, D (x * y) = D x * y + x * D y)
    (mulE : ∀ x y, E (x * y) = E x * y + x * E y)
    (a : K) (z : L) (ha : D (ι (C a)) = 0) (dw : D (ι X) = 1)
    (hz : E z ≠ 0) (chain : ∀ x, D x = D (ι (C a) + (ι X)^2) * E x)
    (root : 1 - 12*a - 64*a^2 = 0)
    (B : PowerSeries K) (hB : schwarzMob D z = ι B) :
    ∃ V : PowerSeries K, ι V = schwarzMob E z *
      ((ι (C a) + (ι X)^2) * (1-12*(ι (C a) + (ι X)^2)-64*(ι (C a) + (ι X)^2)^2))^2 := by
  have hw : ι X ≠ 0 := by
    intro h
    rw [h, map_zero] at dw
    exact zero_ne_one dw
  have hr := congrArg (fun x : K => ι (C x)) root
  simp only [map_sub, map_one, map_mul, map_ofNat, map_pow, map_zero] at hr
  have hc := schwarz_clear_two D E mulD mulE (ι (C a)) (ι X) z
    (fun x => schwarzMob E z * (x * (1-12*x-64*x^2))^2) ha dw hw hz chain hr rfl
  rw [hB] at hc
  refine ⟨C ((8 : K)⁻¹) * ((2 * (X^2 * B) + 3) *
    ((C a + X^2) * (-12 - 128*C a - 64*X^2))^2), ?_⟩
  apply mul_left_cancel₀ (show (8 : L) ≠ 0 by norm_num)
  rw [hc]
  have h8 : (8 : L) * ι (C ((8 : K)⁻¹)) = 1 := by
    have e := congrArg (fun x : K => ι (C x)) (mul_inv_cancel₀ (show (8 : K) ≠ 0 by norm_num))
    simpa only [map_mul, map_ofNat, map_one] using e
  simp only [map_mul, map_add, map_pow, map_ofNat, map_sub, map_neg]
  rw [← mul_assoc, h8, one_mul]

end Q494
