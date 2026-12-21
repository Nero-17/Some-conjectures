import Mathlib

namespace Q494

private theorem schwarz_transport_eval (A : Type*) [CommRing A] [Algebra ℂ A]
    {R : Type*} [CommRing R] (x : A) (g : A →+* R) (i : ℂ →+* R)
    (hg : ∀ c, g (algebraMap ℂ A c) = i c) (P : Polynomial ℂ) :
    g (P.eval₂ (algebraMap ℂ A) x) = P.eval₂ i (g x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, hg,
      Polynomial.eval₂_monomial]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem schwarz_expansion {α L : Type*} [CommRing L]
    (A : Subalgebra ℂ (α → ℂ)) (f x : A) (Q : Polynomial ℂ)
    (h : ∀ z, f.val z = Q.eval (x.val z))
    (φ : A →+* L) (j : ℂ →+* L)
    (hc : ∀ c, φ (algebraMap ℂ A c) = j c) :
    φ f = Q.eval₂ j (φ x) := by
  have hf : f = Q.eval₂ (algebraMap ℂ A) x := by
    apply Subtype.ext
    funext z
    rw [h z]
    let ev : A →+* ℂ := (Pi.evalRingHom (fun _ : α => ℂ) z).comp A.val.toRingHom
    exact (schwarz_transport_eval A x ev (RingHom.id ℂ) (fun _ => rfl) Q).symm
  rw [hf]
  exact schwarz_transport_eval A x φ j hc Q

end Q494
