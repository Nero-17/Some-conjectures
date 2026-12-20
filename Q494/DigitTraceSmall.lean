import Q494.DigitTraceLimit

namespace Q494.Modular
open Filter Topology

theorem digit_limit_scaled {ι : Type*} {l : Filter ι} (p : ℕ) (hp : 1 < p)
    (q h d : ι → ℂ) (hn : ∀ i, q i ≠ 0)
    (hh : Tendsto (fun i => h i / q i) l (𝓝 1))
    (hd : Tendsto (fun i => d i / (q i)^p) l (𝓝 1)) :
    Tendsto (fun i => (q i)^(p-1) * (h i / d i)) l (𝓝 1) := by
  have hx : Tendsto (fun i => q i * (q i)⁻¹) l (𝓝 1) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (mul_inv_cancel₀ (hn i)).symm)
  refine (digit_limit_none p hp q (fun i => (q i)⁻¹) h d hn hx hh hd).congr'
    (Eventually.of_forall fun i => ?_)
  have hpow : q i ^ p = q i ^ (p-1) * q i := by
    rw [← pow_succ, Nat.sub_add_cancel hp.le]
  rw [hpow, mul_assoc, ← mul_assoc (q i) ((q i)⁻¹), mul_inv_cancel₀ (hn i), one_mul]

theorem digit_limit_regular {ι : Type*} {l : Filter ι} (p : ℕ) (hp : 1 < p)
    (q h d : ι → ℂ) (hn : ∀ i, q i ≠ 0)
    (hh : Tendsto (fun i => h i / q i) l (𝓝 1))
    (r : ι → ℂ) (hr : Tendsto r l (𝓝 0)) (he : ∀ i, (r i)^p = q i)
    (hd : Tendsto (fun i => d i / r i) l (𝓝 1)) :
    Tendsto (fun i => (p : ℂ)^2 * h i / d i) l (𝓝 0) := by
  have ht := ((hr.pow (p-1)).mul
    (tendsto_const_nhds (x := (p : ℂ)^2))).mul (hh.div hd one_ne_zero)
  rw [zero_pow (by omega : p-1 ≠ 0), zero_mul, zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hpow : r i ^ (p-1) * r i = q i := by
    rw [← pow_succ, Nat.sub_add_cancel hp.le, he]
  have hc : r i ^ (p-1) * r i * (q i)⁻¹ = 1 := by
    rw [hpow, mul_inv_cancel₀ (hn i)]
  change r i ^ (p-1) * (p : ℂ)^2 * (h i / q i / (d i / r i)) = _
  rw [div_div_eq_mul_div]
  calc
    _ = (r i ^ (p-1) * r i * (q i)⁻¹) * ((p : ℂ)^2 * h i / d i) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hc, one_mul]

end Q494.Modular
