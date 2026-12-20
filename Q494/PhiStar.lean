import Q494.PhiStarSlope
import Q494.PhiStarMod
import Q494.PhiStarUnits

open Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3000000
namespace Q494.PhiEisenstein

local instance (priority := high) starCurveMonoid (p : ℕ) : CommMonoid (Curve p) :=
  (inferInstance : CommRing (Curve p)).toCommMonoid

local instance (priority := high) starLocalMonoid (p : ℕ) : CommMonoid (LocalCurve p) :=
  (inferInstance : CommRing (LocalCurve p)).toCommMonoid

def localScalar (p : ℕ) : ZMod (p^2) →+* LocalCurve p :=
  (algebraMap (Curve p) (LocalCurve p)).comp
    ((Ideal.Quotient.mk (Ideal.span {integralPhi p})).comp (C.comp C))

theorem local_p_sq (p : ℕ) : (p : LocalCurve p)^2 = 0 := by
  rw [← map_natCast (localScalar p), ← map_pow, ← Nat.cast_pow,
    ZMod.natCast_self, map_zero]

theorem local_star_exists (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    ∃ f : LocalCurve p →+* LocalCurve p,
      f (localX p) = localX p ^ p ∧ (p : LocalCurve p) ∣ f (localY p) - localY p ^ p := by
  obtain ⟨v, hv⟩ := (star_slope_unit p hp).exists_right_inv
  obtain ⟨z, ⟨hz, hphi⟩, _⟩ := Newton.frobenius_lift p (local_p_sq p) (local_relation p) hv
  let e := cuspEval (localScalar p) (localX p ^ p) z
  have hx : e (C X) = localX p ^ p := by
    simp only [e, cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hy : e X = z := by simp only [e, cuspEval, coe_eval₂RingHom, eval₂_X]
  have he : ∀ a ∈ Ideal.span {integralPhi p}, e a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hzPhi : e (integralPhi p) = 0 := by
      change e (Newton.phi (C X) X) = 0
      rw [Newton.map_phi, hx, hy, hphi]
    exact (map_mul e (integralPhi p) b).trans (by rw [hzPhi, zero_mul])
  let g : Curve p →+* LocalCurve p := Ideal.Quotient.lift _ e he
  have gx : g (curveX p) = localX p ^ p := hx
  have gy : g (curveY p) = z := hy
  have hd : (p : LocalCurve p) ∣ g (curveY p) - localY p ^ p := by rwa [gy]
  have hu : ∀ a : denoms p, IsUnit (g a) := fun a =>
    star_map_unit p (local_p_sq p) (local_unit_of_diagonal p a.val a.property) _
      (star_mod p g (algebraMap (Curve p) (LocalCurve p)) gx hd a)
  refine ⟨IsLocalization.lift hu, ?_, ?_⟩
  · rw [localX, IsLocalization.lift_eq]
    exact gx
  · rw [localY, IsLocalization.lift_eq]
    exact hd

def localStar (p : ℕ) [Fact p.Prime] (hp : 7 < p) : LocalCurve p →+* LocalCurve p :=
  (local_star_exists p hp).choose

theorem localStar_X (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    localStar p hp (localX p) = localX p ^ p :=
  (local_star_exists p hp).choose_spec.1

theorem localStar_Y (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    (p : LocalCurve p) ∣ localStar p hp (localY p) - localY p ^ p :=
  (local_star_exists p hp).choose_spec.2

theorem localStar_newton (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    (v : LocalCurve p) (hv : Newton.phiY (localX p ^ p) (localY p ^ p) * v = 1) :
    localStar p hp (localY p) =
      localY p ^ p - Newton.phi (localX p ^ p) (localY p ^ p) * v := by
  apply (Newton.lift_iff (local_p_sq p) hv (localStar_Y p hp)).mp
  rw [← localStar_X p hp, ← Newton.map_phi, local_relation, map_zero]

theorem localStar_mod (p : ℕ) [Fact p.Prime] (hp : 7 < p) (J : LocalCurve p) :
    (p : LocalCurve p) ∣ localStar p hp J - J^p := by
  let i := algebraMap (Curve p) (LocalCurve p)
  let f := localStar p hp
  have hm (a : Curve p) : (p : LocalCurve p) ∣ f (i a) - (i a)^p :=
    star_mod p (f.comp i) i (localStar_X p hp) (localStar_Y p hp) a
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (denoms p) J
  change J * i b.val = i a at hab
  obtain ⟨u, hu⟩ := hm a
  obtain ⟨v, hv⟩ := hm b.val
  rw [← hab, map_mul, mul_pow] at hu
  have hb : IsUnit (i b.val) := IsLocalization.map_units (LocalCurve p) b
  obtain ⟨w, hw⟩ := (hb.pow p).exists_right_inv
  change (p : LocalCurve p) ∣ f J - J^p
  refine ⟨(u - f J * v) * w, ?_⟩
  linear_combination w * hu - f J * w * hv - (f J - J^p) * hw

end Q494.PhiEisenstein
