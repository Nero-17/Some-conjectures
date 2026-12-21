import Q494.SunLaws
import Q494.Elliptic71Fixed
import Q494.Elliptic71

namespace Q494.Modular
open scoped ComplexConjugate
open Q494.Eta Q494.Elliptic71Fixed

theorem elliptic71_tprod (f : ℕ → ℂ) :
    (∏' n, conj (f n)) = conj (∏' n, f n) := by
  by_cases h : Multipliable f
  · exact (h.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq
  have hn : ¬ Multipliable (fun n => conj (f n)) := by
    intro he
    apply h
    simpa [Function.comp_def] using (he.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).multipliable
  rw [tprod_eq_one_of_not_multipliable hn, tprod_eq_one_of_not_multipliable h, map_one]

theorem elliptic71_eta (z : ℂ) :
    ModularForm.eta (-conj z) = conj (ModularForm.eta z) := by
  have hp (m : ℝ) : Function.Periodic.qParam m (-conj z) =
      conj (Function.Periodic.qParam m z) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_conj]
    simp [map_ofNat]
    <;> ring_nf
  unfold ModularForm.eta
  rw [hp, map_mul, ← elliptic71_tprod]
  congr 1
  apply tprod_congr
  intro n
  unfold ModularForm.eta_q
  rw [hp, map_sub, map_one, map_pow]

end Q494.Modular

