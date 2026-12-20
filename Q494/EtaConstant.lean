import Q494.ModularPrincipalPlus
import Q494.EtaCMJoin

open UpperHalfPlane Filter Topology
namespace Q494.Eta

noncomputable def phiError (y : ℂ) (z : ℍ) : ℂ :=
  (y-actualX (3*(z : ℂ)))*(y-actualX ((z : ℂ)/3))*
    (y-actualX (((z : ℂ)+1)/3))*(y-actualX (((z : ℂ)+2)/3)) -
      Newton.phi (actualX (z : ℂ)) y

theorem product_of_vanishing (A : Subalgebra ℂ (ℍ → ℂ))
    (hc : ∀ f ∈ A, Asymptotics.IsBigO atImInfty f (fun _ => (1 : ℂ)) →
      ∀ z w, f z = f w)
    (hmem : ∀ y, phiError y ∈ A)
    (hlim : ∀ y, Tendsto (phiError y) atImInfty (𝓝 0))
    (τ : ℂ) (ht : 0 < τ.im) (y : ℂ) :
    (y-actualX (3*τ))*(y-actualX (τ/3))*
      (y-actualX ((τ+1)/3))*(y-actualX ((τ+2)/3)) =
      Newton.phi (actualX τ) y := by
  have hb : Asymptotics.IsBigO atImInfty (phiError y) (fun _ => (1 : ℂ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    have hs := (hlim y).norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))
    filter_upwards [hs] with z hz
    simpa using (show ‖phiError y z‖ ≤ 1 from le_of_lt hz)
  let t : ℍ := ⟨τ,ht⟩
  have he : phiError y = fun _ => phiError y t :=
    funext fun z => hc _ (hmem y) hb z t
  have h := hlim y
  rw [he] at h
  apply sub_eq_zero.mp
  change phiError y t = 0
  exact tendsto_nhds_unique tendsto_const_nhds h

end Q494.Eta
