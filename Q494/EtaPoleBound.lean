import Mathlib

namespace Q494.Eta
open Filter Topology

variable {ι : Type*} {l : Filter ι}

theorem product_pole_bound (z X A B C D : ι → ℂ)
    (h0 : Tendsto z l (𝓝 0)) (hn : ∀ᶠ i in l, z i ≠ 0)
    (hx : Tendsto (fun i => z i ^ 3 * X i) l (𝓝 1))
    (ha : Tendsto (fun i => z i ^ 9 * A i) l (𝓝 1))
    (hb : Tendsto (fun i => z i * B i) l (𝓝 1))
    (c d : ℂ) (hc : Tendsto (fun i => z i * C i) l (𝓝 c))
    (hd : Tendsto (fun i => z i * D i) l (𝓝 d)) (y : ℂ) :
    Tendsto (fun i => (y-A i)*(y-B i)*(y-C i)*(y-D i) / X i^4) l (𝓝 (c*d)) := by
  have ha' := ((h0.pow 9).mul_const y).sub ha
  have hb' := (h0.mul_const y).sub hb
  have hc' := (h0.mul_const y).sub hc
  have hd' := (h0.mul_const y).sub hd
  have ht := (((ha'.mul hb').mul hc').mul hd').div (hx.pow 4) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [hn] with i hi
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  by_cases hiX : X i = 0
  · simp [hiX]
  · field_simp <;> ring

theorem pole_inverse (z X : ι → ℂ)
    (h0 : Tendsto z l (𝓝 0)) (hn : ∀ᶠ i in l, z i ≠ 0)
    (hx : Tendsto (fun i => z i ^ 3 * X i) l (𝓝 1)) :
    Tendsto (fun i => (X i)⁻¹) l (𝓝 0) ∧ ∀ᶠ i in l, X i ≠ 0 := by
  have hX : ∀ᶠ i in l, X i ≠ 0 := by
    filter_upwards [hx.eventually_ne one_ne_zero] with i hi
    exact right_ne_zero_of_mul hi
  refine ⟨?_, hX⟩
  have ht := (h0.pow 3).div hx one_ne_zero
  norm_num at ht
  apply ht.congr'
  filter_upwards [hn, hX] with i hi hiX
  simp only [Pi.div_apply]
  field_simp

end Q494.Eta
