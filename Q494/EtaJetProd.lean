import Q494.EtaJetRing
import Q494.EtaTail
import Q494.EtaXBridge

namespace Q494.Eta
open Filter Topology
noncomputable section

theorem jetMap_germ (a b : analyticRing)
    (h : ∀ᶠ x in 𝓝 (0 : ℂ), evalPoint x a = evalPoint x b) :
    jetMap a = jetMap b := by
  let g : ℂ → ℂ := fun x => (evalPoint x a - evalPoint x b) / x ^ 13
  have hg : ContinuousAt g 0 := by
    apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [h] with x hx
    simp [g, hx]
  let r : analyticRing := ⟨g, hg⟩
  have he : a - b = coord ^ 13 * r := by
    apply Subtype.ext
    funext x
    change evalPoint x (a - b) = evalPoint x (coord ^ 13 * r)
    rw [map_sub, map_mul, map_pow, evalPoint_coord]
    by_cases hx : x = 0
    · subst x
      simp [h.self_of_nhds]
    · exact (mul_div_cancel₀ _ (pow_ne_zero 13 hx)).symm
  apply sub_eq_zero.mp
  rw [← map_sub, he, map_mul, map_pow, jetMap_hz, zero_mul]

variable (q : analyticRing) (hq : evalPoint 0 q = 0) (m : ℕ) (hm : 0 < m)

include hq hm in
theorem etaEuler_comp_continuous :
    ContinuousAt (fun x => etaEuler (evalPoint x q) m) 0 := by
  obtain ⟨g,hg,he⟩ := etaEuler_tail hm
  have hq' : ContinuousAt (fun x => evalPoint x q) 0 := q.property
  have ht : Tendsto (fun x => evalPoint x q) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [hq] using hq'.tendsto
  have hgc : ContinuousAt (fun x => g (evalPoint x q)) 0 := by
    change Tendsto (fun x => g (evalPoint x q)) (𝓝 0) (𝓝 (g (evalPoint 0 q)))
    rw [hq]
    exact hg.tendsto.comp ht
  have hc : ContinuousAt (fun x =>
      (∏ i ∈ Finset.range 12, (1 - (evalPoint x q) ^ (m * (i+1)))) +
      (evalPoint x q) ^ 13 * g (evalPoint x q)) 0 := by
    have hp : ContinuousAt (fun x => evalPoint x (XCert.eulerValue q m)) 0 :=
      (XCert.eulerValue q m).property
    simp only [XCert.eulerValue, map_prod, map_sub, map_one, map_pow] at hp
    exact hp.add ((hq'.pow 13).mul hgc)
  apply hc.congr
  filter_upwards [ht.eventually he] with x hx
  exact hx.symm

def EulerElem (q : analyticRing) (hq : evalPoint 0 q = 0) (m : ℕ) (hm : 0 < m) :
    analyticRing :=
  ⟨fun x => etaEuler (evalPoint x q) m, etaEuler_comp_continuous q hq m hm⟩

@[simp] theorem evalPoint_EulerElem (x : ℂ) (q : analyticRing)
    (hq : evalPoint 0 q = 0) (m : ℕ) (hm : 0 < m) :
    evalPoint x (EulerElem q hq m hm) = etaEuler (evalPoint x q) m := rfl

theorem jetMap_EulerElem (hz : jetMap q ^ 13 = 0) :
    jetMap (EulerElem q hq m hm) = XCert.eulerValue (jetMap q) m := by
  obtain ⟨g,hg,he⟩ := etaEuler_tail hm
  have hq' : ContinuousAt (fun x => evalPoint x q) 0 := q.property
  have ht : Tendsto (fun x => evalPoint x q) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [hq] using hq'.tendsto
  have hgc : ContinuousAt (fun x => g (evalPoint x q)) 0 := by
    change Tendsto (fun x => g (evalPoint x q)) (𝓝 0) (𝓝 (g (evalPoint 0 q)))
    rw [hq]
    exact hg.tendsto.comp ht
  let r : analyticRing := ⟨fun x => g (evalPoint x q), hgc⟩
  have heq : jetMap (EulerElem q hq m hm) =
      jetMap (XCert.eulerValue q m + q ^ 13 * r) := by
    apply jetMap_germ
    filter_upwards [ht.eventually he] with x hx
    simp only [evalPoint_EulerElem, XCert.eulerValue, map_add, map_prod, map_sub,
      map_one, map_pow, map_mul]
    exact hx
  rw [heq, map_add, map_mul, map_pow, hz, zero_mul, add_zero]
  simp only [XCert.eulerValue, map_prod, map_sub, map_one, map_pow]

end
end Q494.Eta
