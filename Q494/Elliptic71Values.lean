import Q494.Elliptic71
import Q494.Elliptic71Fixed
import Q494.Elliptic71Distinct

namespace Q494
open Elliptic71Fixed Modular

theorem elliptic71_values (h : ℂ → ℂ)
    (sep : ∀ z w : ℂ, 0 < z.im → 0 < w.im → h z = h w →
      ∃ a b c d : ℤ, a*d-b*c = 1 ∧ 10 ∣ c ∧ a*z+b = w*(c*z+d))
    (act : ∀ M (z : ℂ), inW2 M → 0 < z.im → fixes M z → wTwo (h z) = h z) :
    ∃ i : ℂ, i^2 = -1 ∧ h (representative 3) = -4 + 2*i ∧
      h (representative (-3)) = -4 + 2*(-i) ∧
      cuspU (h (representative 3)) = -3 + 4*i ∧
      cuspU (h (representative (-3))) = -3 + 4*(-i) ∧
      cuspX (cuspU (h (representative 3))) = 0 ∧
      cuspX (cuspU (h (representative (-3)))) = 0 := by
  obtain ⟨hp, _, _, _, _, wp, fp⟩ := elliptic 3 (Or.inl rfl)
  obtain ⟨hm, _, _, _, _, wm, fm⟩ := elliptic (-3) (Or.inr rfl)
  have hn : h (representative 3) ≠ h (representative (-3)) := by
    intro he
    obtain ⟨a,b,c,d,hd,hc,hf⟩ := sep _ _ hp hm he
    apply elliptic71_distinct a b c d hd hc
    simpa [representative] using hf
  obtain ⟨i, hi, h1, h2⟩ : ∃ i : ℂ, i^2 = -1 ∧ h (representative 3) = -4 + 2*i ∧
      h (representative (-3)) = -4 + 2*(-i) := by
    rcases elliptic71_pair Complex.I _ _ Complex.I_sq (act _ _ wp hp fp)
        (act _ _ wm hm fm) hn with hpair | hpair
    · exact ⟨_, Complex.I_sq, hpair⟩
    · exact ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], hpair.1, by simpa using hpair.2⟩
  obtain ⟨_, hu, hx⟩ := cusp_elliptic_values i hi
  obtain ⟨_, hv, hy⟩ := cusp_elliptic_values (-i) (by rw [neg_sq, hi])
  refine ⟨i, hi, h1, h2, ?_⟩
  rw [h1, h2, hu, hv, hx, hy]
  simp

end Q494
