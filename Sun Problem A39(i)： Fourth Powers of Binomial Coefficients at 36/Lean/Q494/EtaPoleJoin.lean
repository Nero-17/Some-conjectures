import Q494.EtaPoleBound
import Q494.EtaPoleDegree
import Q494.EtaHorner

namespace Q494.Eta
open Filter Topology

theorem correspondence_horner {M ι : Type*} {l : Filter ι} [l.NeBot]
    (X A B C D : M → ℂ) (τ : ι → M) (z : ι → ℂ)
    (h0 : Tendsto z l (𝓝 0)) (hn : ∀ᶠ i in l, z i ≠ 0)
    (hx : Tendsto (fun i => z i ^ 3 * X (τ i)) l (𝓝 1))
    (ha : Tendsto (fun i => z i ^ 9 * A (τ i)) l (𝓝 1))
    (hb : Tendsto (fun i => z i * B (τ i)) l (𝓝 1))
    (c d : ℂ) (hc : Tendsto (fun i => z i * C (τ i)) l (𝓝 c))
    (hd : Tendsto (fun i => z i * D (τ i)) l (𝓝 d))
    (rat : ∀ y : ℂ, ∃ P Q : Polynomial ℂ, (∀ x : ℂ, Q.eval x ≠ 0) ∧
      ∀ t, (y-A t)*(y-B t)*(y-C t)*(y-D t) = P.eval (X t)/Q.eval (X t)) :
    ∀ y : ℂ, ∃ a b c d e : ℂ, ∀ t,
      (y-A t)*(y-B t)*(y-C t)*(y-D t) = horner4 a b c d e (X t) := by
  intro y
  obtain ⟨P,Q,hQ,he⟩ := rat y
  obtain ⟨F,_,hF⟩ := quotient_polynomial P Q hQ
  have hprod (t : M) : (y-A t)*(y-B t)*(y-C t)*(y-D t) = F.eval (X t) :=
    (he t).trans (hF (X t))
  obtain ⟨ht,hne⟩ := pole_inverse z (fun i => X (τ i)) h0 hn hx
  have hlim := product_pole_bound z (fun i => X (τ i)) (fun i => A (τ i))
    (fun i => B (τ i)) (fun i => C (τ i)) (fun i => D (τ i)) h0 hn hx ha hb c d hc hd y
  simp only [hprod] at hlim
  have hdeg := pole_natDegree_le_four X τ F ht hne hlim
  obtain ⟨a,b,c',d',e,h⟩ := polynomial_horner4 F hdeg
  exact ⟨a,b,c',d',e,fun t => (hprod t).trans (h (X t))⟩

end Q494.Eta
