import Q494.SchwarzRational

namespace Q494
open PowerSeries

theorem schwarz56_integral {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [CharZero L] (ι : PowerSeries K →+* L) (hi : Function.Injective ι)
    (A B : Polynomial K) (hcop : IsCoprime A B) (hB : B ≠ 0)
    (cusp : B.eval 0 = 0 → A.eval 0 = 0)
    (branch : ∀ a : K, 1-12*a-64*a^2 = 0 →
      SchwarzRationalChart ι A B (ι (C a)+(ι X)^2))
    (ordinary : ∀ a : K, a ≠ 0 → 1-12*a-64*a^2 ≠ 0 →
      SchwarzRationalChart ι A B (ι (C a)+ι X)) :
    ∃ P : Polynomial K, IsUnit B ∧ A = P*B ∧
      ∀ t S : L, S * B.eval₂ (ι.comp C) t = A.eval₂ (ι.comp C) t →
        S = P.eval₂ (ι.comp C) t := by
  have hu : IsUnit B := by
    apply schwarz_den_unit A B hcop hB
    intro a
    by_cases ha : a = 0
    · subst a
      exact cusp
    by_cases hr : 1-12*a-64*a^2 = 0
    · exact schwarz_den_branch ι hi A B a hr (branch a hr)
    exact schwarz_den_ordinary ι hi A B a (ordinary a ha hr)
  obtain ⟨P,hP⟩ := (show B ∣ A from hu.dvd)
  have he : A = P*B := hP.trans (mul_comm B P)
  exact ⟨P,hu,he,schwarz_eval_cancel ι A B P hu he⟩

end Q494
