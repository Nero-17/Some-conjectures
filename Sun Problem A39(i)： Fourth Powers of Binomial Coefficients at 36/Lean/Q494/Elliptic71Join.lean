import Q494.Elliptic71Conj
import Q494.Coord71Join

namespace Q494.Modular
open Q494.Eta Q494.Elliptic71Fixed

theorem elliptic71_actual {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord) :
    ∃ i : ℂ, i^2 = -1 ∧ coord71H (representative 3) = -4 + 2*i ∧
      coord71H (representative (-3)) = -4 + 2*(-i) ∧
      sunU (representative 3) = -3 + 4*i ∧ sunU (representative (-3)) = -3 + 4*(-i) ∧
      cuspX (sunU (representative 3)) = 0 ∧ cuspX (sunU (representative (-3))) = 0 := by
  obtain ⟨i,hi,hp,hm⟩ := elliptic71_actual_values (fun z hz => (coord71_actual h z hz).2.2.1)
  have hu := (coord71_actual h _ (elliptic 3 (Or.inl rfl)).1).2.1
  have hv := (coord71_actual h _ (elliptic (-3) (Or.inr rfl)).1).2.1
  rw [hp] at hu
  rw [hm] at hv
  obtain ⟨_,hu',hx⟩ := cusp_elliptic_values i hi
  obtain ⟨_,hv',hy⟩ := cusp_elliptic_values (-i) (by rw [neg_sq, hi])
  have h1 : sunU (representative 3) = -3 + 4*i := hu.trans hu'
  have h2 : sunU (representative (-3)) = -3 + 4*(-i) := hv.trans hv'
  exact ⟨i,hi,hp,hm,h1,h2,by rw [h1,hx],by rw [h2,hy]⟩

end Q494.Modular
