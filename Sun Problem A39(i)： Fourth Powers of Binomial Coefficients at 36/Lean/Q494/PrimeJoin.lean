import Q494.ReflectFull
import Q494.DougallJoin
import Q494.T2Join

namespace Q494

/-- The two derivatives retained in the cubic correspondence. -/
def WeightedJet (p : ℕ) : Prop :=
  4 * (4 * franelJet (p^2) p 1 franelCoeff + franelJet (p^2) p 0 franelCoeff) =
    (p : ZMod (p^2)) * (4 * franelJet (p^2) p 0 franelCoeff +
      4 * franelJet (p^2) p 1 logCoeff + franelJet (p^2) p 0 logCoeff)

/-- Reduction of the Wronskian, with the mod-p equality lifted by multiplication by p. -/
def WronskianAt36 (p : ℕ) : Prop :=
  (p : ZMod (p^2)) * (franelJet (p^2) p 0 franelCoeff ^ 2 +
     franelJet (p^2) p 0 franelCoeff * franelJet (p^2) p 1 logCoeff -
     franelJet (p^2) p 0 logCoeff * franelJet (p^2) p 1 franelCoeff) =
    (p : ZMod (p^2)) * franelJet (p^2) p 0 franelCoeff * (jacobiSym 2 p : ZMod (p^2))

def InertValues (p : ℕ) : Prop :=
  franelJet (p^2) p 0 franelCoeff = 0 ∧
    (p : ZMod (p^2)) * franelJet (p^2) p 0 logCoeff = 0 ∧
    (p : ZMod (p^2)) * franelJet (p^2) p 1 logCoeff =
      -(p : ZMod (p^2)) * (jacobiSym 2 p : ZMod (p^2))

theorem prime_U_inert {p : ℕ} (hp : p.Prime) (h : 7 < p) (hi : InertValues p) :
    (p : ℤ)^2 ∣ U p := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, prime_U_reflection hp h,
    hi.1, hi.2.1, sub_zero, mul_zero]

theorem prime_V_from_jets (hd : DougallCleared)
    (hw : ∀ p : ℕ, p.Prime → 7 < p → WeightedJet p)
    (hW : ∀ p : ℕ, p.Prime → 7 < p → WronskianAt36 p)
    (hunit : ∀ p : ℕ, p.Prime → 7 < p → jacobiSym (-30) p = 1 →
      IsUnit (franelJet (p^2) p 0 franelCoeff))
    (hinert : ∀ p : ℕ, p.Prime → 7 < p → jacobiSym (-30) p = -1 → InertValues p)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (p : ℤ)^2 ∣ V p - (p : ℤ) * jacobiSym (p : ℤ) 15 *
      (3 + 4 * jacobiSym (-6) p) := by
  by_cases h : 7 < p
  · obtain ⟨_, _, Q, hq⟩ := reflect_units p hp h
    apply t2_from_reflection_and_branches hp h Q
      (franelJet (p^2) p 0 franelCoeff) (franelJet (p^2) p 1 franelCoeff)
      (franelJet (p^2) p 0 logCoeff) (franelJet (p^2) p 1 logCoeff)
      (hw p hp h) _ (prime_V_reflection (paule_schneider_of_dougall hd) hp h Q hq)
    have hc : (-30 : ℤ).gcd p = 1 := by
      change Nat.Coprime 30 p
      rw [show 30 = 2 * 3 * 5 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
      exact ⟨⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm⟩,
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm⟩
    have hs := jacobiSym.sq_one' hc
    rw [pow_two, jacobiSym.mul_left] at hs
    have hprod : (jacobiSym (-30) p - 1) * (jacobiSym (-30) p + 1) = 0 := by
      linear_combination hs
    have halts : jacobiSym (-30) p = 1 ∨ jacobiSym (-30) p = -1 := by
      rcases mul_eq_zero.mp hprod with hz | hz <;> omega
    rcases halts with hj | hj
    · exact Or.inl ⟨hj, hunit p hp h hj, hW p hp h⟩
    · obtain ⟨ha,hb,hb'⟩ := hinert p hp h hj
      exact Or.inr ⟨hj, by rw [ha,mul_zero], hb, hb'⟩
  · exact t2_small_primes hp ho (by omega)

end Q494
