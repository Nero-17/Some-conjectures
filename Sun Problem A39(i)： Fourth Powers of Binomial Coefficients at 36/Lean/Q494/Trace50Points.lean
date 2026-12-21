import Q494.SunOnto
import Q494.Trace50Infty

namespace Q494
open Q494.Eta

theorem trace50_points {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) :
    ∃ z u v : ℂ, 0 < z.im ∧ 0 < u.im ∧ 0 < v.im ∧
      actualX z = 0 ∧ actualX u = 16 ∧ actualX v = -4 := by
  obtain ⟨z,hz,ez⟩ := Modular.sun_onto h 0
  obtain ⟨u,hu,eu⟩ := Modular.sun_onto h 16
  obtain ⟨v,hv,ev⟩ := Modular.sun_onto h (-4)
  exact ⟨z,u,v,hz,hu,hv,ez,eu,ev⟩

theorem trace50_point_values {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (Q : Polynomial ℂ)
    (he : ∀ z : ℂ, 0 < z.im → schwarzActual actualX z = Q.eval (actualX z)) :
    Q.eval 0 = 1920 ∧ Q.eval 16 = 16^2*(2*16-12)^2*(3/8) ∧
      Q.eval (-4) = (-4)^2*(2*(-4)-12)^2*(3/8) := by
  obtain ⟨z,u,v,hz,hu,hv,ez,eu,ev⟩ := trace50_points h
  refine ⟨trace50_infty actualX z Q ez (he z hz), ?_, ?_⟩
  · rw [← eu, ← he u hu, schwarzActual, eu]
    norm_num
  · rw [← ev, ← he v hv, schwarzActual, ev]
    norm_num

end Q494
