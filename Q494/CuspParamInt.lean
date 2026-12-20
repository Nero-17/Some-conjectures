import Q494.CuspParamPullback

namespace Q494
open PowerSeries

structure CuspIntData (u : PowerSeries ℤ) where
  B : PowerSeries ℤ
  S : PowerSeries ℤ
  F : PowerSeries ℤ
  Q : PowerSeries ℤ
  U : PowerSeries ℤ
  V : PowerSeries ℤ
  W : PowerSeries ℤ
  Y : PowerSeries ℤ
  b0 : constantCoeff B = 1
  s0 : constantCoeff S = 1
  f0 : constantCoeff F = 1
  q0 : constantCoeff Q = 0
  htq : subst (X*B) Q = X
  hqt : subst Q (X*B) = X
  hvq : V = subst Q u
  hq : Q = X * U
  hu : U = V + 6*Q + 25*Q^2*W
  hv : V = 1 - 2*Q + Q^2*Y
  hw : V * W = 1
  hunit : U * subst Q B = 1
  hs : S^2 = (1-16*X)*(1+4*X)
  hparam : (subst Q B - digitTheta (subst Q B)) * F * S = subst Q B
  hf : subst (X*B) F = 1 - digitTheta u * subst (X*B) W
  hdelta : digitTheta (X*B) = X*B * subst (X*B) F * subst (X*B) S

set_option maxHeartbeats 1400000 in
theorem cusp_int_data (u y : PowerSeries ℤ) (hu : u=1-2*X+X^2*y) :
    Nonempty (CuspIntData u) := by
  have hu0 : constantCoeff u = 1 := by rw [hu]; simp
  obtain ⟨w,B,s,θ,hw,hb,_,he,hb0,hs0,he0,hS,hθ⟩ := cusp_eta_param u hu0
  obtain ⟨Q,hq,hqt,htq⟩ := cuspInverse_exists B hb0
  obtain ⟨hs',hs,hp,_⟩ := cusp_param_pullback B Q θ s hb0 hq hqt htq hS hs0 hθ
  let g := cuspSubst Q hq
  have gx : g X = Q := cuspSubst_X _ _
  have hv : g u = 1-2*Q+Q^2*g y := by
    have h := congrArg g hu
    simpa only [map_add,map_sub,map_mul,map_one,map_ofNat,map_pow,gx] using h
  have hU : (g u+6*Q+25*Q^2*g w)*subst Q B = 1 := by
    have h := congrArg g hb
    rw [← cuspSubst_apply _ hq B]
    simpa only [map_mul,map_add,map_pow,map_ofNat,map_one,gx] using h
  have heq : Q * subst Q B = X := by
    rw [← cuspSubst_apply _ hq, map_mul, cuspSubst_X, cuspSubst_apply] at hqt
    exact hqt
  refine ⟨⟨B,subst Q s,subst Q θ,Q,g u+6*Q+25*Q^2*g w,g u,g w,g y,
    hb0,hs',?_,hq,htq,hqt,cuspSubst_apply _ _ _,?_,rfl,hv,?_,hU,hs,hp,?_,?_⟩⟩
  · rw [← cuspSubst_apply _ hq]
    exact cusp_const_subst Q hq θ he0
  · linear_combination (g u+6*Q+25*Q^2*g w) * heq - Q * hU
  · rw [← map_mul,hw,map_one]
  · unfold g
    rw [cuspSubst_apply, cusp_param_return B Q hq htq, cusp_param_return B Q hq htq, he]
  · rw [cusp_param_return B Q hq htq, cusp_param_return B Q hq htq, hθ]

end Q494

