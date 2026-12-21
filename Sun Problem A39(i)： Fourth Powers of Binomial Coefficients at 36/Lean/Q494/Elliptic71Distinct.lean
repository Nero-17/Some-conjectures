import Mathlib

namespace Q494

theorem elliptic71_distinct (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hc : 10 ∣ c) :
    (a : ℂ) * ((3 + Complex.I) / 10) + b ≠
      ((-3 + Complex.I) / 10) * ((c : ℂ) * ((3 + Complex.I) / 10) + d) := by
  intro h
  have he : ((3 * (a : ℂ) + 10 * b + c + 3 * d) + (a - (d : ℂ)) * Complex.I) = 0 := by
    linear_combination 10 * h + (c : ℂ) / 10 * Complex.I_sq
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  norm_num [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im,
    Complex.mul_im, Complex.sub_im] at hr hi
  have hd : a - d = 0 := by exact_mod_cast hi
  have hb : 3 * a + 10 * b + c + 3 * d = 0 := by
    apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℝ)))
    push_cast
    linarith
  obtain ⟨k, rfl⟩ := hc
  have had : d = a := by omega
  subst d
  have hs : (a + 3 * k) ^ 2 + k ^ 2 = 1 := by
    linear_combination hdet + k * hb
  have hk : -1 ≤ k ∧ k ≤ 1 := by
    constructor <;> by_contra hn
    · have : k ≤ -2 := by omega
      nlinarith [sq_nonneg (a + 3 * k)]
    · have : 2 ≤ k := by omega
      nlinarith [sq_nonneg (a + 3 * k)]
  have ha : -1 ≤ a + 3 * k ∧ a + 3 * k ≤ 1 := by
    constructor <;> by_contra hn
    · have : a + 3 * k ≤ -2 := by omega
      nlinarith [sq_nonneg k]
    · have : 2 ≤ a + 3 * k := by omega
      nlinarith [sq_nonneg k]
  have hz : k = 0 := by omega
  have haz : a = 0 := by omega
  simp [hz, haz] at hs

end Q494
