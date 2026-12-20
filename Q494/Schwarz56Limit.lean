import Q494.Schwarz56Join

namespace Q494
open Filter Topology

set_option maxHeartbeats 1600000 in
theorem schwarz56_limit {α : Type*} {l : Filter α} (q z : α → ℂ) (X : ℂ → ℂ)
    (a b c : ℂ) (ha : a ≠ 0)
    (hq : Tendsto q l (𝓝 0)) (hn : ∀ i, q i ≠ 0)
    (hx : Tendsto (fun i => q i * X (z i)) l (𝓝 1))
    (hi : Tendsto (fun i => q i * deriv X (z i)) l (𝓝 a))
    (hj : Tendsto (fun i => q i * deriv (deriv X) (z i)) l (𝓝 b))
    (hk : Tendsto (fun i => q i * deriv (deriv (deriv X)) (z i)) l (𝓝 c)) :
    ∃ C : ℂ, Tendsto (fun i => q i ^ 4 * schwarzActual X (z i)) l (𝓝 C) := by
  have hp := hx.sub (hq.mul_const 16)
  have hm := hx.add (hq.mul_const 4)
  simp only [zero_mul, sub_zero, add_zero] at hp hm
  refine ⟨_, Tendsto.congr' ?_ ((((hx.pow 2).mul (hp.pow 2)).mul (hm.pow 2) |>.mul
    (((hj.pow 2).const_mul (3/2)).sub (hk.mul hi))).div (hi.pow 4) (pow_ne_zero _ ha))⟩
  filter_upwards [hx.eventually_ne one_ne_zero, hp.eventually_ne one_ne_zero,
    hm.eventually_ne one_ne_zero, hi.eventually_ne ha] with i h0 h1 h2 h3
  have hX := right_ne_zero_of_mul h0
  have hD := right_ne_zero_of_mul h3
  have hR : (X (z i)-16)*(X (z i)+4) ≠ 0 := by
    rw [← mul_sub] at h1
    rw [← mul_add] at h2
    exact mul_ne_zero (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)
  change (q i * X (z i))^2 * (q i * X (z i) - q i * 16)^2 *
    (q i * X (z i) + q i * 4)^2 *
    (3/2 * (q i * deriv (deriv X) (z i))^2 -
      (q i * deriv (deriv (deriv X)) (z i)) * (q i * deriv X (z i))) /
    (q i * deriv X (z i))^4 = q i ^ 4 * schwarzActual X (z i)
  rw [schwarzActual, if_neg hX, if_neg hR]
  field_simp [hn i, hD]
  <;> ring

end Q494
