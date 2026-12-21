import Q494.EtaConstant

open UpperHalfPlane
namespace Q494.Eta

private theorem phi_map_eval {R : Type*} [CommRing R] (ev : R →+* ℂ) (x c : R) :
    Newton.phi (ev x) (ev c) = ev (Newton.phi x c) := by
  simp only [Newton.phi, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem phiError_mem (A : Subalgebra ℂ (ℍ → ℂ))
    (hx : (fun z : ℍ => actualX (z : ℂ)) ∈ A)
    (y : ℂ)
    (hp : (fun z : ℍ =>
      (y-actualX (3*(z : ℂ)))*(y-actualX ((z : ℂ)/3))*
      (y-actualX (((z : ℂ)+1)/3))*(y-actualX (((z : ℂ)+2)/3))) ∈ A) :
    phiError y ∈ A := by
  let x : A := ⟨_, hx⟩
  let c : A := algebraMap ℂ A y
  have he : (fun z : ℍ => Newton.phi (actualX (z : ℂ)) y) =
      (Newton.phi x c).val := by
    funext z
    let ev : A →+* ℂ := (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp A.val.toRingHom
    exact phi_map_eval ev x c
  have hm : (fun z : ℍ => Newton.phi (actualX (z : ℂ)) y) ∈ A := by
    rw [he]
    exact (Newton.phi x c).property
  exact A.sub_mem hp hm

end Q494.Eta
