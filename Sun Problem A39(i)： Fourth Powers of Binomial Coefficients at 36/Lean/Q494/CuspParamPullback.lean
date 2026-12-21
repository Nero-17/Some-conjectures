import Q494.CuspParamEta
import Q494.CuspInverse

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_param_return (B Q : PowerSeries R) (hq : constantCoeff Q = 0)
    (htq : subst (X*B) Q = X) (Y : PowerSeries R) :
    subst (X*B) (subst Q Y) = Y := by
  have ht : constantCoeff (X*B) = 0 := by simp
  rw [← cuspSubst_apply _ ht, ← cuspSubst_apply _ hq, cusp_comp,
    cuspSubst_apply, htq, ← map_algebraMap_eq_subst_X]
  ext n
  simp

theorem cusp_param_pullback (B Q Θ S : PowerSeries R)
    (hb : constantCoeff B = 1) (hq : constantCoeff Q = 0)
    (hqt : subst Q (X*B) = X) (htq : subst (X*B) Q = X)
    (hs : S^2=(1-16*(X*B))*(1+4*(X*B))) (hs0 : constantCoeff S = 1)
    (hθ : digitTheta (X*B)=X*B*Θ*S) :
    constantCoeff (subst Q S) = 1 ∧
    (subst Q S)^2 = (1-16*X)*(1+4*X) ∧
    (subst Q B - digitTheta (subst Q B)) * subst Q Θ * subst Q S = subst Q B ∧
    digitTheta (X*B)^2 = (X*B)^2 * Θ^2 * ((1-16*(X*B))*(1+4*(X*B))) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← cuspSubst_apply _ hq]
    exact cusp_const_subst Q hq S hs0
  · have h := congrArg (cuspSubst Q hq) hs
    have hX : cuspSubst Q hq X * cuspSubst Q hq B = X := by
      rw [← map_mul, cuspSubst_apply, hqt]
    simp only [map_pow, map_mul, map_sub, map_one, map_ofNat, map_add, hX] at h
    rw [cuspSubst_apply] at h
    exact h
  · apply cusp_param_inverse B Q _ _ hb hq hqt htq
    rw [cusp_param_return B Q hq htq, cusp_param_return B Q hq htq, hθ]
  · rw [hθ, mul_pow, mul_pow, hs]

theorem cusp_param_construct (U : PowerSeries R) (hu : constantCoeff U = 1) :
    ∃ W B S Θ Q : PowerSeries R, U*W=1 ∧ (U+6*X+25*X^2*W)*B=1 ∧
      S=(U-25*X^2*W)*B ∧ Θ=1-digitTheta U*W ∧
      constantCoeff B=1 ∧ constantCoeff S=1 ∧ constantCoeff Θ=1 ∧
      constantCoeff Q=0 ∧ subst Q (X*B)=X ∧ subst (X*B) Q=X ∧
      constantCoeff (subst Q S) = 1 ∧
      (subst Q S)^2 = (1-16*X)*(1+4*X) ∧
      (subst Q B - digitTheta (subst Q B)) * subst Q Θ * subst Q S = subst Q B ∧
      digitTheta (X*B)^2 = (X*B)^2 * Θ^2 * ((1-16*(X*B))*(1+4*(X*B))) := by
  obtain ⟨W,B,S,Θ,hw,hb,hs,he,hb0,hs0,he0,hS,hθ⟩ := cusp_eta_param U hu
  obtain ⟨Q,hq,hqt,htq⟩ := cuspInverse_exists B hb0
  exact ⟨W,B,S,Θ,Q,hw,hb,hs,he,hb0,hs0,he0,hq,hqt,htq,
    cusp_param_pullback B Q Θ S hb0 hq hqt htq hS hs0 hθ⟩

end Q494
