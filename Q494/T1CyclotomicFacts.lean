import Q494.T1CyclotomicReduction

namespace Q494.Modular

theorem cmIntegralSix_root31 {ζ : ℂ} (hζ : ζ ^ 31 = 1) : ζ ∈ cmIntegralSix := by
  apply cmIntegralSix_mem
  apply IsIntegral.of_pow (n := 31) (by decide)
  rw [hζ]
  exact isIntegral_one

theorem cmIntegralSix_inv36 : (36 : ℂ)⁻¹ ∈ cmIntegralSix := by
  have h6 : (6 : ℂ)⁻¹ ∈ cmSixRing := Subring.subset_closure (by simp)
  rw [show (36 : ℂ)⁻¹ = ((6 : ℂ)⁻¹)^2 by norm_num]
  exact cmSixRing_le_integral (cmSixRing.pow_mem h6 2)

theorem cmIntegralSix_radical : cmRadical ∈ cmIntegralSix :=
  cmSixRing_le_integral cmSixRadical.property

end Q494.Modular
