import Q494.EtaCMPositive
import Q494.EtaCMAxis

namespace Q494.Eta

theorem fricke_root
    (h : (quotient ModularForm.eta uRow (-1 / (10 * cmTau)))^12 *
      (quotient ModularForm.eta uRow cmTau)^12 = 25^12) :
    quotient ModularForm.eta uRow (-1 / (10 * cmTau)) =
      25 / quotient ModularForm.eta uRow cmTau := by
  have ht : cmTau = (cmTau.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [cmTau_re]
  have hs : -1 / (10 * cmTau) = ((cmTau.im / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← cmTau_fricke]
    push_cast
    calc
      _ = (cmTau.im : ℂ) * Complex.I / 3 :=
        congrArg (fun z : ℂ => z / 3) ht
      _ = _ := by ring
  obtain ⟨a, ha, ea⟩ := u_imaginary_positive (cmTau.im / 3)
    (div_pos cmTau_im_pos (by norm_num))
  obtain ⟨b, hb, eb⟩ := u_imaginary_positive cmTau.im cmTau_im_pos
  rw [← hs] at ea
  rw [← ht] at eb
  rw [ea, eb, ← mul_pow] at h
  have hp : (a * b)^12 = (25 : ℝ)^12 := by exact_mod_cast h
  have he : a * b = 25 := by
    rcases lt_trichotomy (a * b) (25 : ℝ) with hlt | heq | hgt
    · exact False.elim ((pow_lt_pow_left₀ hlt (mul_pos ha hb).le
        (by decide : (12 : ℕ) ≠ 0)).ne hp)
    · exact heq
    · exact False.elim ((pow_lt_pow_left₀ hgt (by norm_num)
        (by decide : (12 : ℕ) ≠ 0)).ne hp.symm)
  rw [ea, eb]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hb.ne')).mpr
  exact_mod_cast he

end Q494.Eta
