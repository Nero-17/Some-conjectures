import Q494.CuspInverse
import Q494.CuspChange

namespace Q494
open PowerSeries

theorem cusp_trace_coordinate (p : ℕ) [Fact p.Prime]
    (u P F E : PowerSeries (ZMod (p^2))) (hu : constantCoeff u = 1)
    (htrace : subst (X*u) P * subst (X^p) (u * subst (X*u) F) =
      subst (X*u) F * u^p + (p : PowerSeries (ZMod (p^2))) ^ 3 * E) :
    ∃ Q V Z : PowerSeries (ZMod (p^2)), constantCoeff Q = 0 ∧
      subst Q (X*u) = X ∧ subst (X*u) Q = X ∧ constantCoeff V = 1 ∧
      V = subst Q u ∧ Q * V = X ∧
      subst (Q ^ p) (X*u) = X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) ∧
      V ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) =
        subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) V ∧
      P * (V ^ p * ((1 + (p : PowerSeries (ZMod (p^2))) * Z) *
        subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) F)) =
        F * V ^ p + (p : PowerSeries (ZMod (p^2))) ^ 3 * subst Q E := by
  obtain ⟨Q,hq,hqt,htq⟩ := cuspInverse_exists u hu
  obtain ⟨V,Z,hv,he,hQV,hT,hV⟩ := cusp_coordinate_exists p u Q hu hq hqt htq
  refine ⟨Q,V,Z,hq,hqt,htq,hv,he,hQV,hT,hV,?_⟩
  have ht : constantCoeff (X*u) = 0 := by simp
  have hp := (Fact.out : p.Prime).pos
  have hpq : constantCoeff (Q^p) = 0 := by rw [map_pow,hq,zero_pow hp.ne']
  have hpx : constantCoeff ((X : PowerSeries (ZMod (p^2)))^p) = 0 := by
    rw [map_pow,constantCoeff_X,zero_pow hp.ne']
  have hback (G : PowerSeries (ZMod (p^2))) : cuspSubst Q hq (subst (X*u) G) = G := by
    rw [← cuspSubst_apply _ ht, cusp_comp, cuspSubst_apply, hqt,
      ← PowerSeries.map_algebraMap_eq_subst_X]
    ext n
    simp
  have huV : cuspSubst (X*u) ht V = u := by
    rw [he, ← cuspSubst_apply _ hq, cusp_comp, cuspSubst_apply, htq,
      ← PowerSeries.map_algebraMap_eq_subst_X]
    ext n
    simp
  have hstep (G : PowerSeries (ZMod (p^2))) :
      cuspSubst (Q^p) hpq (cuspSubst (X*u) ht G) =
        subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) G := by
    rw [cusp_comp, cuspSubst_apply, hT]
  have hh := congrArg (cuspSubst Q hq) htrace
  rw [map_mul, hback, ← cuspSubst_apply _ hpx, cusp_comp, map_pow, cuspSubst_X,
    map_add, map_mul, hback, map_pow, map_mul, map_pow, map_natCast,
    cuspSubst_apply _ hq u, ← he, cuspSubst_apply _ hq E] at hh
  rw [← cuspSubst_apply _ hpq, map_mul, ← cuspSubst_apply _ ht F,
    hstep, ← huV, hstep, ← hV, mul_assoc (V ^ p)] at hh
  exact hh

end Q494
