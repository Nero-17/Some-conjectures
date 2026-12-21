import Q494.ModularHeckeFinal
import Q494.SunReverse

namespace Q494.Modular
open Polynomial Filter Topology

theorem split50_lower {α ι : Type*} [Fintype ι] {p : ℕ} (hp : 0 < p)
    (T U : α → ℂ) (hu : ∀ z, T z * U z = 1) (roots : ι → α → ℂ)
    (hpoly : ∀ j < p, ∃ P : Polynomial ℂ, P.natDegree ≤ 2*p ∧
      ∀ z, U z ^ (p+1) * (∏ i, (X - C (roots i z))).coeff j = P.eval (U z)) :
    ∃ a : ℕ → ℕ → ℂ, ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (2*p+1), algebraMap ℂ (α → ℂ) (a j i) * T^i := by
  classical
  choose P hd he using hpoly
  refine ⟨fun j i => if hj : j < p then (P j hj).coeff (2*p - i) else 0, ?_⟩
  intro j hj
  funext z
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, dif_pos hj]
  have em : (∏ i, (X - C (roots i))).coeff j z =
      (∏ i, (X - C (roots i z))).coeff j := by
    change Pi.evalRingHom (fun _ : α => ℂ) z ((∏ i, (X - C (roots i))).coeff j) = _
    rw [product_coeff_map]
    rfl
  have hn : U z ≠ 0 := by
    intro hz
    have e := hu z
    rw [hz, mul_zero] at e
    exact zero_ne_one e
  have ht : T z = 1 / U z := (eq_div_iff hn).2 (hu z)
  rw [em, ht]
  exact sun_reverse_coeff hp (hd j hj) hn (he j hj z)

end Q494.Modular
