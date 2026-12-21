import Q494.EtaJetProd
import Q494.EtaScaledX
import Q494.EtaXUnit

namespace Q494.Eta
open Filter Topology
noncomputable section

def scaledElem (q : analyticRing) (hq : evalPoint 0 q = 0) : analyticRing :=
  ⟨fun z => scaledX (evalPoint z q), by
    have hc : ContinuousAt (fun z : ℂ => evalPoint z q) 0 := by
      simpa only [evalPoint] using q.property
    have hs : ContinuousAt scaledX (evalPoint 0 q) := by rw [hq]; exact scaledX_cont
    exact hs.comp (f := fun z : ℂ => evalPoint z q) (x := 0) hc⟩

@[simp] theorem eval_scaledElem (i : ℂ) (q : analyticRing) (hq : evalPoint 0 q = 0) :
    evalPoint i (scaledElem q hq) = scaledX (evalPoint i q) := rfl

theorem jet_scaledElem (q : analyticRing) (hq : evalPoint 0 q = 0)
    (hz : jetMap q ^ 13 = 0) :
    jetMap (scaledElem q hq) = XCert.evalInt (jetMap q) XCert.qX := by
  let a := EulerElem q hq 1 (by decide) * EulerElem q hq 2 (by decide)
  let b := EulerElem q hq 5 (by decide) * EulerElem q hq 10 (by decide)
  have ht : Tendsto (fun i => evalPoint i q) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun i => evalPoint i q) 0 := q.property
    simpa only [hq] using hc.tendsto
  have he : jetMap (scaledElem q hq * (a^2*b^2)) =
      jetMap ((a^2)^2 + 6*q*(a^2*b^2) + 25*q^2*(b^2)^2) := by
    apply jetMap_germ
    filter_upwards [ht.eventually scaledX_clear] with i hi
    simp only [a,b,map_mul,map_pow,map_ofNat,map_add,eval_scaledElem,evalPoint_EulerElem]
    exact hi
  simp only [map_mul,map_pow,map_ofNat,map_add] at he
  refine XCert.qX_from_eta _ hz _ ((jetMap a)^2) ((jetMap b)^2) ?_ ?_ he
  · rw [show jetMap a = _ from map_mul jetMap _ _,
      jetMap_EulerElem q hq 1 (by decide) hz, jetMap_EulerElem q hq 2 (by decide) hz]
  · rw [show jetMap b = _ from map_mul jetMap _ _,
      jetMap_EulerElem q hq 5 (by decide) hz, jetMap_EulerElem q hq 10 (by decide) hz]

end
end Q494.Eta
