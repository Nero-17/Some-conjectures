import Q494.Coord71Jet
import Q494.Coord71JetPrincipal

namespace Q494.Modular
open Filter Topology Function Q494.Eta UpperHalfPlane
noncomputable section

theorem coord71_limits :
    Tendsto (fun z : UpperHalfPlane => quotient ModularForm.eta hRow z - sunU z)
      atImInfty (𝓝 (-1)) ∧
    Tendsto (fun z : UpperHalfPlane => (quotient ModularForm.eta hRow z - sunU z + 1) *
      quotient ModularForm.eta hRow z) atImInfty (𝓝 4) ∧
    Tendsto (fun z : UpperHalfPlane => 1 / quotient ModularForm.eta hRow z)
      atImInfty (𝓝 0) := by
  obtain ⟨e1,e2,e5,e10⟩ := coord71_euler
  have hh := (e1.cube.mul e5).div (e2.mul e10.cube)
  have hu := ((e1.mul e2).div (e5.mul e10)).sq
  norm_num at hh hu
  obtain ⟨r,hr,r0,er⟩ := hh
  obtain ⟨s,hs,s0,es⟩ := hu
  let q := fun z : UpperHalfPlane => Periodic.qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
  have hn (z : UpperHalfPlane) : q z ≠ 0 := Complex.exp_ne_zero _
  have hr' : Tendsto (fun z => r (q z)) atImInfty (𝓝 1) := r0 ▸ hr.tendsto.comp hq
  have hs' : Tendsto (fun z => s (q z)) atImInfty (𝓝 (-3)) := s0 ▸ hs.tendsto.comp hq
  have hd : Tendsto (fun z : UpperHalfPlane => r (q z) - s (q z)) atImInfty (𝓝 4) := by
    convert hr'.sub hs' using 2 <;> norm_num
  have he : ∀ᶠ z : UpperHalfPlane in atImInfty,
      quotient ModularForm.eta hRow z - sunU z = -1 + q z * (r (q z) - s (q z)) := by
    filter_upwards [hq.eventually er,hq.eventually es] with z h k
    unfold sunU
    rw [coord71_h_product, eta_u_product]
    rw [h,k]
    have hne := hn z
    unfold q at hne ⊢
    field_simp <;> ring
  have ht : Tendsto (fun z : UpperHalfPlane => q z * quotient ModularForm.eta hRow z)
      atImInfty (𝓝 1) := by
    have ht' : Tendsto (fun z => 1 + (-3 : ℂ)*q z + q z^2*r (q z)) atImInfty (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add
        ((tendsto_const_nhds (x := (-3 : ℂ))).mul hq)).add ((hq.pow 2).mul hr')
    apply ht'.congr'
    filter_upwards [hq.eventually er] with z h
    rw [coord71_h_product,h]
    exact (mul_inv_cancel_left₀ (hn z) _).symm
  refine ⟨?_,?_,?_⟩
  · have ha := (tendsto_const_nhds (x := (-1 : ℂ))).add (hq.mul hd)
    simp only [zero_mul,add_zero] at ha
    exact ha.congr' (he.mono fun _ h => h.symm)
  · have ha := hd.mul ht
    simp only [mul_one] at ha
    apply ha.congr'
    filter_upwards [he] with z hz
    rw [hz]
    ring
  · have ha := hq.div ht (by norm_num)
    simp only [zero_div] at ha
    apply ha.congr'
    filter_upwards with z
    simpa only [mul_one] using mul_div_mul_left (1 : ℂ)
      (quotient ModularForm.eta hRow z) (hn z)

end
end Q494.Modular

