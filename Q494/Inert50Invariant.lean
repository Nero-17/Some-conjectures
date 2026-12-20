import Q494.Inert50Product
import Q494.InertLaws
import Q494.SunInvHCore

namespace Q494.Modular
open Q494.Eta

theorem inertSunClear_modular {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {p : ℕ} (hp : Odd p)
    (j : ℕ) (_ : j ≤ 32) (g χ : ℤ) (hl : cmLabel g χ)
    (W : IntMat) (hw : InW10 g W) (z : ℂ) (hz : 0 < z.im) :
    inertClear (p-1) (inertSunN p) sunInvH j (fracAct W z) =
    inertClear (p-1) (inertSunN p) sunInvH j z := by
  refine inertClear_modular h _ _ _ _ hl hw z hz ?_
    (fun _ hv w hw' => inertSunN_slash h hp hl hv w hw')
  have hs : (χ : ℂ)^(p-1) = 1 := by
    have hsq : (χ : ℂ)^2 = 1 := by
      rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
    obtain ⟨m,hm⟩ := hp
    rw [show p-1 = 2*m by omega, pow_mul, hsq, one_pow]
  have he := congrArg (fun a : ℂ => a^(p-1)) (sun_actual_signs h hl hw z hz).2.1
  simp only [slashTwo, mul_pow, div_pow, ← pow_mul, hs, one_mul] at he
  have hd := (sunU_labels h sunU_two sunU_ten hl hw).1
  have ha := div_ne_zero (pow_ne_zero (p-1) (show (W.det : ℂ) ≠ 0 by
    exact_mod_cast ne_of_gt hd))
    (pow_ne_zero (2*(p-1)) (positive_action W z hd hz).1)
  unfold sunInvH
  rw [sun_actual_invariant h hl hw z hz, div_pow, div_pow, ← he,
    div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ ha]

end Q494.Modular
