import Q494.WMatrixJoin

namespace Q494
open Polynomial

set_option maxHeartbeats 2000000 in
theorem jet50_matrix_square {p : ℕ} [Fact p.Prime] (n : ℕ)
    (A B C E F G H J U V S T D Ds : (ZMod (p^2))[X])
    (L : (ZMod (p^2))[X])
    (h11 : X^n ∣ F - (A*U + (p : (ZMod (p^2))[X])*B*S))
    (h12 : X^n ∣ G - (A*V + (p : (ZMod (p^2))[X])*B*T))
    (h21 : X^n ∣ H - (C*U + (p : (ZMod (p^2))[X])*E*S))
    (h22 : X^n ∣ J - (C*V + (p : (ZMod (p^2))[X])*E*T))
    (hd : X^n ∣ (p : (ZMod (p^2))[X])*F-(F*J-G*H)*L)
    (hu : X^n ∣ U^2-(U*T-V*S)^2*Ds)
    (hl : X^n ∣ D-L^2) :
    X^n ∣ (((A*E-B*C)^2*D-A^2*Ds)*U^2).map (doubleRed p) := by
  have hdet := wm_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ h11 h12 h21 h22
  have hp : (p : (ZMod (p^2))[X])^2 = 0 := by
    rw [← map_natCast (Polynomial.C : ZMod (p^2) →+* (ZMod (p^2))[X]),
      ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  have hx : X^n ∣ (p : (ZMod (p^2))[X]) * (F-A*U) := by
    convert dvd_mul_of_dvd_right h11 (p : (ZMod (p^2))[X]) using 1
    <;> linear_combination B*S*hp
  have hy : X^n ∣ (p : (ZMod (p^2))[X]) * (F-(A*E-B*C)*(U*T-V*S)*L) := by
    convert dvd_add hd (dvd_mul_of_dvd_left hdet L) using 1
    <;> ring
  have hv' := wm_cancel n _ hx
  have hw' := wm_cancel n _ hy
  have hu' := wm_cancel n _ (dvd_mul_of_dvd_right hu (p : (ZMod (p^2))[X]))
  have hl' := wm_cancel n _ (dvd_mul_of_dvd_right hl (p : (ZMod (p^2))[X]))
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow] at hv' hw' hu' hl' ⊢
  exact wm_square _ _ _ _ _ _ _ _ _ hv' hw' hu' hl'

end Q494


