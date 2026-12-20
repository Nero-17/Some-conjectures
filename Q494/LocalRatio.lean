import Q494.LocalJacobian
import Q494.EtaRatio
import Q494.PhiStar

noncomputable section
namespace Q494.CurveValue
open Q494.PhiEisenstein

variable {S T : Type*} [CommRing S] [CommRing T]

theorem corrected_ratio_root (p : ℕ) (ho : Odd p) (J Js invJp half : S)
    (hv : J^p * invJp = 1) (hh : 2 * half = 1) :
    2 * J * J^((p-1)/2) * Eta.correctedRatio p J Js invJp half =
      J * (J^((p-1)/2))^2 + Js := by
  have he : (p-1)/2 * 2 + 1 = p := by obtain ⟨k, hk⟩ := ho; omega
  have hpow : J * (J^((p-1)/2))^2 = J^p := by rw [← pow_mul, ← pow_succ', he]
  unfold Eta.correctedRatio
  calc
    _ = 2 * (J * (J^((p-1)/2))^2) * (1 + (Js * invJp - 1) * half) := by ring
    _ = _ := by
      rw [hpow]
      linear_combination J^p * (Js * invJp - 1) * hh + Js * hv

theorem corrected_ratio_map (p : ℕ) (f : S →+* T) (J Js invJp half : S) :
    f (Eta.correctedRatio p J Js invJp half) =
      Eta.correctedRatio p (f J) (f Js) (f invJp) (f half) := by
  simp only [Eta.correctedRatio, map_mul, map_add, map_sub, map_pow, map_one]

theorem ratio_inverses (p : ℕ) (J : S) (hu : IsUnit (2*J)) :
    ∃ invJp half : S, J^p * invJp = 1 ∧ 2 * half = 1 := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hv : J * (2*w) = 1 := by linear_combination hw
  refine ⟨(2*w)^p, J*w, ?_, ?_⟩
  · rw [← mul_pow, hv, one_pow]
  · rw [← mul_assoc, hw]

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000

theorem local_JC_ratio (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (theta : LocalCurve p →+ LocalCurve p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (htx : theta (localX p) = -localX p) :
    ∃ J C invJp half : LocalCurve p,
      J * jacDen (localX p) (localY p) = 9 * jacDen (localY p) (localX p) ∧
      theta J = 2 * J * C ∧ IsUnit (2*J) ∧ J^p * invJp = 1 ∧ 2 * half = 1 ∧
      2*J*J^((p-1)/2)*Eta.correctedRatio p J (localStar p hp J) invJp half =
        J*(J^((p-1)/2))^2 + localStar p hp J := by
  obtain ⟨J, C, hj, hc, hu, _, _⟩ := local_jacobian p hp theta rule htx
  obtain ⟨v, w, hv, hw⟩ := ratio_inverses p J hu
  exact ⟨J, C, v, w, hj, hc, hu, hv, hw,
    corrected_ratio_root p ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      J (localStar p hp J) v w hv hw⟩

end Q494.CurveValue
