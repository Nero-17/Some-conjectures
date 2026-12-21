import Q494.LocalParamGerm
import Q494.LocalParamAnalytic

namespace Q494.ParamGerm
open Filter Topology PowerSeries
variable {ι : Type*} {l : Filter ι} {q : ι → ℂ}

private noncomputable def trace50C (l : Filter ι) (q : ι → ℂ) :
    ℂ →+* ring l q :=
  (const ι).codRestrict (ring l q) (fun c n => good_const l q n c)

private theorem trace50_eval {R : Type*} [CommRing R]
    (g : ring l q →+* R) (j : ℂ →+* R) (hg : ∀ c, g (trace50C l q c) = j c)
    (P : Polynomial ℂ) (t : ring l q) :
    g (P.eval₂ (trace50C l q) t) = P.eval₂ j (g t) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => rw [Polynomial.eval₂_add, map_add, hp, hr, Polynomial.eval₂_add]
  | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, hg,
      Polynomial.eval₂_monomial]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem trace50_q_series [l.NeBot] (hq : Tendsto q l (𝓝 0)) (hn : ∀ i, q i ≠ 0)
    (H Iseries J K t : ring l q) (P : Polynomial ℂ)
    (h : ∀ᶠ i in l, 2 * (eval l q i H)^2 * P.eval (eval l q i t) * (eval l q i Iseries)^4 =
      (eval l q i H - 16*q i)^2 * (eval l q i H + 4*q i)^2 *
        (3*(eval l q i J)^2 - 2*eval l q i K*eval l q i Iseries)) :
    2 * (expansion l q H)^2 * P.eval₂ C (expansion l q t) * (expansion l q Iseries)^4 =
      (expansion l q H - 16*X)^2 * (expansion l q H + 4*X)^2 *
        (3*(expansion l q J)^2 - 2*expansion l q K*expansion l q Iseries) := by
  let f := 2 * H^2 * P.eval₂ (trace50C l q) t * Iseries^4 -
    (H - 16*parameter hq)^2 * (H + 4*parameter hq)^2 * (3*J^2 - 2*K*Iseries)
  have hf : ∀ᶠ i in l, eval l q i f = 0 := by
    filter_upwards [h] with i hi
    have he := trace50_eval (eval l q i) (RingHom.id ℂ) (fun _ => rfl) P t
    have hz : eval l q i (parameter hq) = q i := rfl
    simp only [f, map_sub, map_mul, map_pow, map_ofNat, map_add, he, hz]
    exact sub_eq_zero.mpr hi
  have hzero := CurveValue.param_germ_zero (eval l q) (expansion l q) (parameter hq)
    rfl (Eventually.of_forall hn) (divisible hq hn) regular f hf
  have he := trace50_eval (expansion l q) C (fun _ => rfl) P t
  have hz : expansion l q (parameter hq) = X := rfl
  simp only [f, map_sub, map_mul, map_pow, map_ofNat, map_add, he, hz] at hzero
  exact sub_eq_zero.mp hzero

end Q494.ParamGerm
