import Q494.CuspParamEtaDiff
import Q494.CuspParamEtaSquare
import Q494.CuspParam

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_eta_inverse_diff (N B T H : PowerSeries R) (hb : N * B = 1)
    (hn : digitTheta N = N - T * H) :
    digitTheta (X*B) = X*B*T*(H*B) := by
  have he := congrArg digitTheta hb
  rw [digitTheta_mul, hn, show digitTheta (1 : PowerSeries R) = 0 by simp [digitTheta]] at he
  have hx : digitTheta (X : PowerSeries R) = X := by simp [digitTheta, derivative_X]
  rw [digitTheta_mul, hx]
  linear_combination X * B * he - X * (B + digitTheta B) * hb

theorem cusp_eta_param (U : PowerSeries R) (hu : constantCoeff U = 1) :
    ∃ W B S Θ : PowerSeries R, U*W=1 ∧ (U+6*X+25*X^2*W)*B=1 ∧
      S=(U-25*X^2*W)*B ∧ Θ=1-digitTheta U*W ∧
      constantCoeff B=1 ∧ constantCoeff S=1 ∧ constantCoeff Θ=1 ∧
      S^2=(1-16*(X*B))*(1+4*(X*B)) ∧ digitTheta (X*B)=X*B*Θ*S := by
  have u : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨W,hw⟩ := u.exists_right_inv
  have hn : constantCoeff (U+6*X+25*X^2*W) = 1 := by simp [hu]
  have n : IsUnit (U+6*X+25*X^2*W) :=
    isUnit_iff_constantCoeff.mpr (by rw [hn]; exact isUnit_one)
  obtain ⟨B,hb⟩ := n.exists_right_inv
  have hb0 := congrArg constantCoeff hb
  rw [map_mul,hn,one_mul,map_one] at hb0
  refine ⟨W,B,(U-25*X^2*W)*B,1-digitTheta U*W,hw,hb,rfl,rfl,hb0,?_,?_,
    cusp_eta_square X U W B hw hb, cusp_eta_inverse_diff _ _ _ _ hb (cusp_eta_diff U W hw)⟩
  · simp [hu,hb0]
  · simp [digitTheta]

end Q494
