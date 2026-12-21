import Q494.WMatrixRho
import Q494.WMatrixDet
import Q494.WMatrixSquare
import Q494.WMatrixCast

namespace Q494
open Polynomial

/-- The two logarithmic columns in (16.8), after clearing the inverse.
The entries G and J and the parameter t already contain the factor p. -/
structure WMColumns {R : Type*} [CommRing R]
    (m p A B C E F G H J U V S T D Ds : R) : Prop where
  row11 : m ∣ F - (A*U + p*B*S)
  row12 : m ∣ G - (A*V + p*B*T)
  row21 : m ∣ H - (C*U + p*E*S)
  row22 : m ∣ J - (C*V + p*E*T)
  rho : ∃ t r L : R, m ∣ G-F*t ∧ m ∣ J-(H*t+p*F*r) ∧ m ∣ 1-r*L*F ∧ m ∣ D-L^2
  rhoSigma : ∃ t r L : R, m ∣ V-U*t ∧ m ∣ T-(S*t+1*U*r) ∧ m ∣ 1-r*L*U ∧ m ∣ Ds-L^2

theorem wm_columns_square {p : ℕ} [Fact p.Prime] (n : ℕ)
    (A B C E F G H J U V S T D Ds : (ZMod (p^2))[X])
    (h : WMColumns (X^n) (p : (ZMod (p^2))[X]) A B C E F G H J U V S T D Ds) :
    X^n ∣ (((A*E-B*C)^2*D-A^2*Ds)*U^2).map (doubleRed p) := by
  obtain ⟨t,r,L,hg,hj,hr,hl⟩ := h.rho
  obtain ⟨u,s,M,hv,ht,hs,hm⟩ := h.rhoSigma
  have hdet := wm_det _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.row11 h.row12 h.row21 h.row22
  have hd := wm_rho _ _ _ _ _ _ _ _ _ hg hj hr
  have hu := wm_rho_square _ _ _ _ _ _ _ _ _ hv ht hs hm
  have hp : (p : (ZMod (p^2))[X])^2 = 0 := by
    rw [← map_natCast (Polynomial.C : ZMod (p^2) →+* (ZMod (p^2))[X]),
      ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  have hx : X^n ∣ (p : (ZMod (p^2))[X]) * (F-A*U) := by
    convert dvd_mul_of_dvd_right h.row11 (p : (ZMod (p^2))[X]) using 1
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
