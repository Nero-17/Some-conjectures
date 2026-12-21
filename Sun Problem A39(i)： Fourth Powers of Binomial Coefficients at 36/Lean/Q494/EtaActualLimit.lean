import Q494.EtaJetX
import Q494.EtaXShift
import Q494.EtaBranchLimit
import Q494.EtaPhiLimit

namespace Q494.Eta
open Filter Topology PhiCert UpperHalfPlane
noncomputable section

def branchParam (d j : ℕ) : analyticRing := constPoint branchW ^ j * coord ^ d

theorem branchParam_zero (d j : ℕ) (hd : d ≠ 0) : evalPoint 0 (branchParam d j) = 0 := by
  simp [branchParam, zero_pow hd]

def actualBranch (d j : ℕ) (hd : d ≠ 0) : analyticRing :=
  constPoint branchW ^ (2*j) * scaledElem (branchParam d j) (branchParam_zero d j hd)

theorem branch_eval (i : ℂ) (d j : ℕ) (hd : d ≠ 0) :
    evalPoint i (actualBranch d j hd) = branchW^(2*j) * scaledX (branchW^j * i^d) := by
  simp [actualBranch,branchParam]

theorem actual_limit (y : ℂ) : Tendsto (phiError y) atImInfty (𝓝 0) := by
  apply phiError_tendsto scaledX scaledX_eq y
  let w := jetMap (constPoint branchW)
  let z := jetMap coord
  have hw : w^2+w+1=0 := by
    have he : constPoint branchW ^ 2 + constPoint branchW + 1 = 0 := by
      apply Subtype.ext
      funext i
      exact branchW_quad
    simpa only [map_pow,map_add,map_one,map_zero,w] using congrArg jetMap he
  have hz : z^13 = 0 := jetMap_hz
  have hj (d j : ℕ) (hd : d ≠ 0) :
      jetMap (actualBranch d j hd) =
      w^(2*j) * XCert.evalInt (w^j*z^d) XCert.qX := by
    have hq : jetMap (branchParam d j)^13=0 := by
      rw [branchParam,map_mul,map_pow,map_pow,mul_pow,← pow_mul (jetMap coord) d 13,
        Nat.mul_comm d 13,pow_mul (jetMap coord) 13 d,jetMap_hz,zero_pow hd,mul_zero]
    rw [actualBranch,map_mul,map_pow,jet_scaledElem _ _ hq,branchParam,map_mul,map_pow,map_pow]
  have h := cusp_limit evalPoint jetMap w coord
    (actualBranch 3 0 (by decide)) (actualBranch 9 0 (by decide))
    (actualBranch 1 0 (by decide)) (actualBranch 1 1 (by decide)) (actualBranch 1 2 (by decide))
    (constPoint y) hw hz jetMap_hker evalPoint_reg evalPoint_h0 evalPoint_hn
    ((hj 3 0 (by decide)).trans (evalRow_series_3_0 w z hw hz).symm)
    ((hj 9 0 (by decide)).trans (evalRow_series_9_0 w z hw hz).symm)
    ((hj 1 0 (by decide)).trans (evalRow_series_1_0 w z hw hz).symm)
    ((hj 1 1 (by decide)).trans (evalRow_series_1_1 w z hw hz).symm)
    ((hj 1 2 (by decide)).trans (evalRow_series_1_2 w z hw hz).symm)
  simpa [branch_eval] using h

end
end Q494.Eta
