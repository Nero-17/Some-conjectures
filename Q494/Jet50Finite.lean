import Q494.Jet50Regular
import Q494.Jet50Infinity
import Q494.ModularRotationSeries
import Q494.ModularQParam

namespace Q494.Modular
open Filter Topology PowerSeries Q494.ParamGerm Function Q494.Eta
set_option maxHeartbeats 4000000

private theorem jet50_scale (c : ℂ) (a : PowerSeries ℤ) :
    subst (C c * X) (PowerSeries.map (Int.castRingHom ℂ) a) =
      PowerSeries.mk (fun n => ((coeff n a : ℤ) : ℂ) * c^n) := by
  have hc : PowerSeries.constantCoeff (C c * X) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hb : HasSubst (C c * X) := HasSubst.of_constantCoeff_zero hc
  ext n
  rw [coeff_subst' hb, coeff_mk]
  simp only [smul_eq_mul, coeff_map, mul_pow, ← map_pow, coeff_C_mul]
  rw [finsum_eq_single _ n]
  · simp [coeff_X_pow]
  · intro i hi
    simp [coeff_X_pow, hi, Ne.symm hi]

theorem jet50_hfin {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    {p : ℕ} [Fact p.Prime] {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (u r : PowerSeries ℤ) (hr : u * (1 + X*r) = 1)
    (h : Tendsto z l (𝓝 0)) (hn : ∀ j, z j ≠ 0) (τ : ι → ℂ)
    (i : ZMod p)
    (ha : ((fun j => sunH sunU (τ j) / z j ^ p), PowerSeries.map (Int.castRingHom ℂ) u) ∈
      ParamGerm.ring l (fun j => z j ^ p))
    (hb : ((fun j => sunH sunU (fracAct (hecke p (some i)) (τ j)) / (ζ^i.val * z j)),
      PowerSeries.map (Int.castRingHom ℂ) u) ∈ ParamGerm.ring l (fun j => ζ^i.val * z j)) :
    ((fun j => traceRoot p (sunH sunU) (hecke p (some i)) (τ j)),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z := by
  have hp := (Fact.out : p.Prime)
  have hnP : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let w := fun j => ζ^i.val * z j
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using (h.const_mul (ζ^i.val))
  have hnw (j : ι) : w j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz.ne_zero hp.ne_zero)) (hn j)
  let a : ParamGerm.ring l z := ⟨_, compose_power h id tendsto_id p hp.pos
    (fun _ => rfl) (⟨_,ha⟩ : ParamGerm.ring l (fun j => z j ^ p))⟩
  let b : ParamGerm.ring l w := ⟨_,hb⟩
  have hi : expansion l w b * PowerSeries.map (Int.castRingHom ℂ) (1 + X*r) = 1 := by
    change PowerSeries.map (Int.castRingHom ℂ) u * _ = 1
    rw [← map_mul, hr, map_one]
  let d : ParamGerm.ring l w := ⟨_, infinity_inverse hw hnw hb hi⟩
  let e := parameter hw ^ (p-1) * d
  let f : ParamGerm.ring l z := ⟨_, compose_scale h id tendsto_id (ζ^i.val)
    (fun _ => rfl) e⟩
  have ef : expansion l z f = regularRotation p ζ r i.val := by
    change subst (C (ζ^i.val) * X) (expansion l w (parameter hw ^ (p-1) * d)) = _
    rw [map_mul, map_pow (expansion l w) (parameter hw), ← rotationSeries_eq hp.one_lt hz, ← jet50_scale,
      rotationSeries, map_mul, map_pow (PowerSeries.map (Int.castRingHom ℂ)) X,
      PowerSeries.map_X]
    rfl
  have ea : expansion l z a = traceAtPowerHom hp.pos u := by
    rw [traceAtPowerHom, RingHom.comp_apply, cuspSubst_apply]
    <;> rfl
  let y := (p : ParamGerm.ring l z)^2 * a * f
  have ey : expansion l z y = traceAtPowerHom hp.pos ((p : PowerSeries ℤ)^2*u) *
      regularRotation p ζ r i.val := by
    simp only [y, map_mul, map_pow, map_natCast, ea, ef]
  rw [← ey]
  suffices (fun j => traceRoot p (sunH sunU) (hecke p (some i)) (τ j)) = y.val.1 by
    rw [this]
    exact y.property
  funext j
  change traceRoot p (sunH sunU) (hecke p (some i)) (τ j) = eval l z j y
  simp only [y, map_mul, map_pow, map_natCast]
  change traceRoot p (sunH sunU) (hecke p (some i)) (τ j) =
    (p : ℂ)^2 * (sunH sunU (τ j) / z j ^ p) * eval l w j (parameter hw ^ (p-1) * d)
  rw [map_mul, map_pow]
  change traceRoot p (sunH sunU) (hecke p (some i)) (τ j) =
    (p : ℂ)^2 * (sunH sunU (τ j) / z j ^ p) *
      (w j ^ (p-1) * (sunH sunU (fracAct (hecke p (some i)) (τ j)) / w j)⁻¹)
  have ew : w j ^ (p-1) * w j = z j ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    unfold w
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  rw [inv_div, ← mul_div_assoc (w j ^ (p-1)) (w j), ew]
  unfold traceRoot slashTwo
  have hd : ((hecke p (some i)).det : ℂ) = p := by simp [hecke, Matrix.det_fin_two]
  have hv : rowValue (hecke p (some i)) 1 (τ j) = (p : ℂ) := by simp [hecke, rowValue]
  rw [hd, hv]
  by_cases hzero : sunH sunU (fracAct (hecke p (some i)) (τ j)) = 0
  · simp [hzero]
  · field_simp [hn j, hzero, hnP] <;> ring

end Q494.Modular
