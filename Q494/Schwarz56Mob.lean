import Q494.SchwarzActualGL
import Q494.SchwarzActualTransform

namespace Q494
open Matrix UpperHalfPlane Filter Topology
open scoped MatrixGroups

theorem schwarz_actual_gl_invariant (X : ℂ → ℂ)
    (ha : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ X z)
    (G : GL (Fin 2) ℝ) (hG : 0 < G.det.val)
    (hi : ∀ z : ℍ, X ↑(G • z) = X (z : ℂ)) (z : ℍ) :
    schwarzActual X ↑(G • z) = schwarzActual X (z : ℂ) := by
  obtain ⟨g,a,b,c,d,hz,hg,hd,hn,hl⟩ := schwarz_actual_gl G hG z
  rw [← hz]
  refine schwarz_actual_transform X g a b c d _ hd hn (Eventually.of_forall hg)
    (ha _ z.im_pos) ?_ ?_
  · rw [hz]
    exact ha _ (G • z).im_pos
  · filter_upwards [hl] with u hu
    obtain ⟨v,hv,he⟩ := hu
    rw [he, hi v, hv]

end Q494
