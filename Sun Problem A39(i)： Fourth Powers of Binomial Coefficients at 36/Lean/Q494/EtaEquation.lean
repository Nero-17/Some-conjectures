import Q494.EtaPhiJoin
import Q494.EtaInfiniteRows
import Q494.EtaPoleJoin
import Q494.EtaRegular

namespace Q494.Eta.PhiCert
open Filter Topology

theorem equation_from_euler {R S ι M : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [T2Space S]
    {l : Filter ι} [l.NeBot] (ev : ι → R →+* ℂ) (π : R →+* S)
    (hπ : Continuous π) (w z x a b c d : R) (hw : (π w)^2+π w+1=0)
    (hz : π z ^ 13 = 0) (hker : ∀ r, π r = 0 → z^13 ∣ r)
    (reg : ∀ r, ∃ v, Tendsto (fun i => ev i r) l (𝓝 v))
    (h0 : Tendsto (fun i => ev i z) l (𝓝 0)) (hn : ∀ᶠ i in l, ev i z ≠ 0)
    (hx : EulerBranch w z x 3 0) (ha : EulerBranch w z a 9 0)
    (hb : EulerBranch w z b 1 0) (hc : EulerBranch w z c 1 1) (hd : EulerBranch w z d 1 2)
    (const : ∀ y : ℂ, ∃ r : R, ∀ i, ev i r = y)
    (X A B C D : M → ℂ) (τ : ι → M)
    (hX : Tendsto (fun i => ev i z ^ 3 * X (τ i)) l (𝓝 1))
    (hA : Tendsto (fun i => ev i z ^ 9 * A (τ i)) l (𝓝 1))
    (hB : Tendsto (fun i => ev i z * B (τ i)) l (𝓝 1))
    (u v : ℂ) (hC : Tendsto (fun i => ev i z * C (τ i)) l (𝓝 u))
    (hD : Tendsto (fun i => ev i z * D (τ i)) l (𝓝 v))
    (expansions : ∀ᶠ i in l, X (τ i) = ev i x / ev i z^3 ∧
      A (τ i) = ev i a / ev i z^9 ∧ B (τ i) = ev i b / ev i z ∧
      C (τ i) = ev i c / ev i z ∧ D (τ i) = ev i d / ev i z)
    (onto : Function.Surjective X)
    (rational : ∀ y : ℂ, ∃ P Q : Polynomial ℂ, IsCoprime P Q ∧
      ∀ t, (y-A t)*(y-B t)*(y-C t)*(y-D t)*Q.eval (X t) = P.eval (X t))
    (t : M) (y : ℂ) :
    (y-A t)*(y-B t)*(y-C t)*(y-D t) = Newton.phi (X t) y := by
  obtain ⟨ex,ea,eb,ec,ed⟩ := infinite_five_rows π hπ w z x a b c d hw hz hx ha hb hc hd
  obtain ⟨ht,hne⟩ := pole_inverse (fun i => ev i z) (fun i => X (τ i)) h0 hn hX
  have rat := chart_product X A B C D onto rational
  have hp := correspondence_horner X A B C D τ (fun i => ev i z) h0 hn hX hA hB u v hC hD rat
  exact modular_equation ev π (π w) z x a b c d hw hz hker reg h0 hn ex ea eb ec ed
    const X A B C D τ ht hne expansions hp t y

end Q494.Eta.PhiCert
