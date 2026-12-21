import Q494.EtaPhiScaled
import Q494.EtaPhiZero

namespace Q494.Eta.PhiCert
open Filter Topology

theorem map_scaled {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z x y : R) :
    f (scaledPhi z x y) = scaledPhi (f z) (f x) (f y) := by
  simp only [scaledPhi, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem cusp_limit {R S ι : Type*} [CommRing R] [CommRing S]
    {l : Filter ι} (ev : ι → R →+* ℂ) (π : R →+* S)
    (w : S) (z x a b c d y : R) (hw : w^2+w+1=0)
    (hz : π z ^ 13 = 0) (hker : ∀ r, π r = 0 → z^13 ∣ r)
    (reg : ∀ r, ∃ v, Tendsto (fun i => ev i r) l (𝓝 v))
    (h0 : Tendsto (fun i => ev i z) l (𝓝 0)) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hx : π x = evalRow w (π z) (series 3 0))
    (ha : π a = evalRow w (π z) (series 9 0))
    (hb : π b = evalRow w (π z) (series 1 0))
    (hc : π c = evalRow w (π z) (series 1 1))
    (hd : π d = evalRow w (π z) (series 1 2)) :
    Tendsto (fun i =>
      (ev i y - ev i a / ev i z^9) * (ev i y - ev i b / ev i z) *
      (ev i y - ev i c / ev i z) * (ev i y - ev i d / ev i z) -
      Newton.phi (ev i x / ev i z^3) (ev i y)) l (𝓝 0) := by
  have he : π (((z^9*y-a)*(z*y-b))*((z*y-c)*(z*y-d)) - scaledPhi z x y) = 0 := by
    have hj := jet_identity w (π z) (π y) hw hz
    rw [evalY_productRows w (π z) (π y) hw hz, pow_one] at hj
    simp only [map_sub, map_mul, map_pow, map_scaled, hx, ha, hb, hc, hd]
    exact sub_eq_zero.mpr hj
  obtain ⟨r, hr⟩ := hker _ he
  obtain ⟨v, hv⟩ := reg r
  have ht := h0.mul hv
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hn] with i hi
  have h := congrArg (ev i) hr
  simp only [map_sub, map_mul, map_pow, map_scaled] at h
  have heq := scaledPhi_eq (ev i z) (ev i y) (ev i x / ev i z^3)
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 hi)] at heq
  rw [heq] at h
  apply mul_left_cancel₀ (pow_ne_zero 12 hi)
  rw [← mul_assoc, ← pow_succ, ← h]
  field_simp <;> ring

end Q494.Eta.PhiCert
