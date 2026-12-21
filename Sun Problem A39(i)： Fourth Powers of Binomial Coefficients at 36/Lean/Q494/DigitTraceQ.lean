import Q494.SunEta

namespace Q494.Modular
open Function.Periodic Filter
open scoped Topology

theorem digit_q_none (p : ℕ) (z : ℂ) :
    qParam 1 ((p : ℂ)*z) = (qParam 1 z)^p := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem digit_q_some (p : ℕ) (hp : 0 < p) (j : ZMod p) (z : ℂ) :
    (qParam 1 ((z + (j.val : ℂ))/(p : ℂ)))^p = qParam 1 z := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← digit_q_none, show (p : ℂ) * ((z + (j.val : ℂ))/(p : ℂ)) =
    z + (j.val : ℂ) by field_simp]
  unfold qParam
  calc
    _ = Complex.exp (2 * Real.pi * Complex.I * z + (j.val : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      congr 1
      push_cast
      ring

theorem digit_q_root {ι : Type*} {l : Filter ι} (p : ℕ) (hp : 0 < p) (f : ι → ℂ)
    (hf : Tendsto (fun i => (f i)^p) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf (ε^p) (pow_pos hε p)] with i hi
  rw [dist_zero_right, norm_pow] at hi
  rw [dist_zero_right]
  exact lt_of_not_ge (fun h => hi.not_ge (pow_le_pow_left₀ hε.le h p))

end Q494.Modular
