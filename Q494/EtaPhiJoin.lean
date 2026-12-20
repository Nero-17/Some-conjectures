import Q494.EtaPhiLimit

namespace Q494.Eta.PhiCert
open Filter Topology

theorem modular_equation {R S ι M : Type*} [CommRing R] [CommRing S]
    {l : Filter ι} [l.NeBot] (ev : ι → R →+* ℂ) (π : R →+* S)
    (w : S) (z x a b c d : R) (hw : w^2+w+1=0)
    (hz : π z ^ 13 = 0) (hker : ∀ r, π r = 0 → z^13 ∣ r)
    (reg : ∀ r, ∃ v, Tendsto (fun i => ev i r) l (𝓝 v))
    (h0 : Tendsto (fun i => ev i z) l (𝓝 0)) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hx : π x = evalRow w (π z) (series 3 0))
    (ha : π a = evalRow w (π z) (series 9 0))
    (hb : π b = evalRow w (π z) (series 1 0))
    (hc : π c = evalRow w (π z) (series 1 1))
    (hd : π d = evalRow w (π z) (series 1 2))
    (const : ∀ y : ℂ, ∃ r : R, ∀ i, ev i r = y)
    (X A B C D : M → ℂ) (τ : ι → M)
    (hX : Tendsto (fun i => (X (τ i))⁻¹) l (𝓝 0))
    (hN : ∀ᶠ i in l, X (τ i) ≠ 0)
    (expansions : ∀ᶠ i in l, X (τ i) = ev i x / ev i z^3 ∧
      A (τ i) = ev i a / ev i z^9 ∧ B (τ i) = ev i b / ev i z ∧
      C (τ i) = ev i c / ev i z ∧ D (τ i) = ev i d / ev i z)
    (poly : ∀ y : ℂ, ∃ a b c d e : ℂ, ∀ t,
      (y-A t)*(y-B t)*(y-C t)*(y-D t) = horner4 a b c d e (X t))
    (t : M) (y : ℂ) :
    (y-A t)*(y-B t)*(y-C t)*(y-D t) = Newton.phi (X t) y := by
  apply phi_of_cusp X A B C D τ hX hN poly _ t y
  intro u
  obtain ⟨r, hr⟩ := const u
  apply (cusp_limit ev π w z x a b c d r hw hz hker reg h0 hn hx ha hb hc hd).congr'
  filter_upwards [expansions] with i hi
  rw [hr, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]

end Q494.Eta.PhiCert
