import Mathlib

namespace Q494.Modular
open Filter Topology

theorem digit_limit_none {ι : Type*} {l : Filter ι} (p : ℕ) (hp : 1 < p)
    (q x h d : ι → ℂ) (hn : ∀ i, q i ≠ 0)
    (hx : Tendsto (fun i => q i * x i) l (𝓝 1))
    (hh : Tendsto (fun i => h i / q i) l (𝓝 1))
    (hd : Tendsto (fun i => d i / (q i)^p) l (𝓝 1)) :
    Tendsto (fun i => (q i)^p * (x i * (h i / d i))) l (𝓝 1) := by
  have ht := (hx.mul hh).div hd one_ne_zero
  rw [one_mul, div_one] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp

  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hc := mul_inv_cancel₀ (hn i)
  linear_combination q i ^ p * x i * h i * (d i)⁻¹ * hc

theorem digit_limit_some {ι : Type*} {l : Filter ι} (p : ℕ) (hp : 1 < p)
    (q x h d : ι → ℂ) (hn : ∀ i, q i ≠ 0)
    (hx : Tendsto (fun i => q i * x i) l (𝓝 1))
    (hh : Tendsto (fun i => h i / q i) l (𝓝 1))
    (r : ι → ℂ) (hr : Tendsto r l (𝓝 0)) (he : ∀ i, (r i)^p = q i)
    (hd : Tendsto (fun i => d i / r i) l (𝓝 1)) :
    Tendsto (fun i => (q i)^p * (x i * ((p:ℂ)^2 * h i / d i))) l (𝓝 0) := by
  have hpp : 1 < p*p := by nlinarith
  have ht := ((hr.pow (p*p-1)).mul
    (tendsto_const_nhds (x := (p : ℂ)^2))).mul ((hx.mul hh).div hd one_ne_zero)
  rw [zero_pow (by omega : p*p-1 ≠ 0), zero_mul, zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  have hpow : r i ^ (p*p-1) * r i = q i ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hpp.le, pow_mul, he]
  rw [← hpow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hc := mul_inv_cancel₀ (hn i)
  linear_combination r i ^ (p*p-1) * r i * (p : ℂ)^2 * x i * h i * (d i)⁻¹ * hc

end Q494.Modular

