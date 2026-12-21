import Q494.CuspReduce
import Q494.CuspChange
import Q494.CuspInverse

namespace Q494
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem trace67_integer (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ)
    (b u v w F : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (hu : u = b * subst (X*b) F) (hu0 : constantCoeff u = 1)
    (hv : v * subst (X^p) u = 1)
    (h : (∑ i ∈ Finset.range p,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (b^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * X^p * u * w))) :
    ∃ Q : PowerSeries ℤ, constantCoeff Q = 0 ∧ subst Q (X*b) = X ∧
      subst (X*b) Q = X ∧ ∀ n < p,
        ((coeff n (F * subst Q b ^ p) : ℤ) : ℂ) = a n := by
  obtain ⟨c,ha,hc⟩ := Modular.trace_integral_prefix p a b u v w hb h
  obtain ⟨Q,hq,hqt,htq⟩ := cuspInverse_exists b hb
  have ht : constantCoeff (X*b) = 0 := by simp
  have hx : constantCoeff ((X : PowerSeries ℤ)^p) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  have du : (X : PowerSeries ℤ)^1 ∣ u - 1 := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [show n = 0 by omega, coeff_zero_eq_constantCoeff_apply, map_sub, hu0, map_one, sub_self]
  obtain ⟨d,hd⟩ := du
  rw [pow_one, sub_eq_iff_eq_add] at hd
  have dv : v - 1 = X^p * (-v * cuspSubst (X^p) hx d) := by
    rw [← cuspSubst_apply _ hx, hd, map_add, map_mul, cuspSubst_X, map_one] at hv
    linear_combination hv
  let P : PowerSeries ℤ := ∑ i ∈ Finset.range p, C (c i) * X^i
  have dp : X^p ∣ cuspSubst (X*b) ht P - cuspSubst (X*b) ht F * b^p := by
    rw [cuspSubst_apply, cuspSubst_apply, show subst (X*b) P = _ from
      (cusp_finite_poly p c b).2, hc]
    refine ⟨b^(p-1) * (u * (-v * cuspSubst (X^p) hx d) + (p : PowerSeries ℤ)^3*u*w), ?_⟩
    have he : subst (X*b) F * b^p = b^(p-1) * u := by
      rw [hu, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, mul_comm]
    rw [he]
    linear_combination b^(p-1) * u * dv
  obtain ⟨r,hr⟩ := dp
  have back (f : PowerSeries ℤ) : cuspSubst Q hq (cuspSubst (X*b) ht f) = f := by
    rw [cusp_comp, cuspSubst_apply, hqt, ← PowerSeries.map_algebraMap_eq_subst_X]
    ext n
    simp
  have e := congrArg (cuspSubst Q hq) hr
  rw [map_sub, map_mul, back, back, map_pow, map_mul, map_pow, cuspSubst_X,
    cuspSubst_apply Q hq b] at e
  have dq : (X : PowerSeries ℤ)^1 ∣ Q := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [show n = 0 by omega, coeff_zero_eq_constantCoeff_apply, hq]
  rw [pow_one] at dq
  have dd : X^p ∣ P - F * subst Q b ^ p := by
    rw [e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dq p) _
  refine ⟨Q,hq,hqt,htq,?_⟩
  intro n hn
  have en := X_pow_dvd_iff.mp dd n hn
  rw [map_sub, sub_eq_zero] at en
  rw [← en, ← ha n hn]
  congr 1
  unfold P
  rw [map_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [coeff_C_mul]
    simp [coeff_X_pow]
  · intro i _ hi
    rw [coeff_C_mul]
    simp [coeff_X_pow, hi, hi.symm]

end Q494

