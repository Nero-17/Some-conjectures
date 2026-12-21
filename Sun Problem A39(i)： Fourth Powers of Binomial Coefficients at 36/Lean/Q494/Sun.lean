import Q494.T1SplitJoin
import Q494.InertJoin
import Q494.DoubleJoin
import Q494.A39H3Wrapper

namespace Q494

def SunSplit (p : ℕ) : Prop :=
  ∃ x y : ℤ,
      ((p : ℤ) = x^2 + 30*y^2 ∧ jacobiSym 2 p = 1 ∧ jacobiSym (p : ℤ) 3 = 1 ∧
       jacobiSym (p : ℤ) 5 = 1 ∧ (↑(p^2) : ℤ) ∣ U p - (4*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 3*x^2 + 10*y^2 ∧ jacobiSym 2 p = -1 ∧ jacobiSym (p : ℤ) 3 = 1 ∧
       jacobiSym (p : ℤ) 5 = -1 ∧ (↑(p^2) : ℤ) ∣ U p - (12*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 2*x^2 + 15*y^2 ∧ jacobiSym 2 p = 1 ∧ jacobiSym (p : ℤ) 3 = -1 ∧
       jacobiSym (p : ℤ) 5 = -1 ∧ (↑(p^2) : ℤ) ∣ U p - (8*x^2-2*(p : ℤ))) ∨
      ((p : ℤ) = 5*x^2 + 6*y^2 ∧ jacobiSym 2 p = -1 ∧ jacobiSym (p : ℤ) 3 = -1 ∧
       jacobiSym (p : ℤ) 5 = 1 ∧ (↑(p^2) : ℤ) ∣ U p - (2*(p : ℤ)-20*x^2))

def SunUnweighted (p : ℕ) : Prop :=
  (jacobiSym (-30) p = -1 ∧ (p : ℤ)^2 ∣ U p) ∨
    (jacobiSym (-30) p = 1 ∧ SunSplit p)

def SunWeighted (p : ℕ) : Prop :=
  (p : ℤ)^2 ∣ V p - (p : ℤ) * jacobiSym (p : ℤ) 15 * (3 + 4 * jacobiSym (-6) p)

/-- The open geometric and differential identities are all explicit inputs. -/
theorem sun_from_correspondences
    (hd : DougallCleared)
    (hsplit : ∀ p : ℕ, p.Prime → 7 < p → jacobiSym (-30) p = 1 →
      ∃ T a, SplitHeckeInput p T a)
    (hinert : ∀ (p : ℕ) [Fact p.Prime], 7 < p → jacobiSym (-30) p = -1 →
      InertHeckeInput p)
    (hW : ∀ p : ℕ, p.Prime → 7 < p → DoubleW p)
    (hcurve : ∀ p : ℕ, p.Prime → 7 < p → WeightedJet p) :
    (∀ p : ℕ, p.Prime → 5 < p → SunUnweighted p) ∧
    (∀ p : ℕ, p.Prime → Odd p → SunWeighted p) ∧
    (∀ n : ℕ, 0 < n → (n : ℤ) ∣ V n) := by
  have inert (p : ℕ) (hp : p.Prime) (h : 7 < p)
      (hj : jacobiSym (-30) p = -1) : InertValues p := by
    letI : Fact p.Prime := ⟨hp⟩
    exact double_inert_values p h (hW p hp h) (inert_jet_zero h hj (hinert p h hj))
  have split (p : ℕ) (hp : p.Prime) (h : 7 < p) (hj : jacobiSym (-30) p = 1) :
      IsUnit (franelJet (p^2) p 0 franelCoeff) ∧ SunSplit p := by
    obtain ⟨T,a,ha⟩ := hsplit p hp h hj
    exact split_join_table hp h hj ha
  refine ⟨?_, ?_, V_divisible⟩
  · intro p hp h
    by_cases hlarge : 7 < p
    · have hc : (-30 : ℤ).gcd p = 1 := by
        change Nat.Coprime 30 p
        rw [show 30 = 2*3*5 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
        have small (a : ℕ) (ha : 0 < a) (hlt : a < p) : a.Coprime p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm
        exact ⟨⟨small 2 (by decide) (by omega), small 3 (by decide) (by omega)⟩,
          small 5 (by decide) (by omega)⟩
      have hs := jacobiSym.sq_one' hc
      rw [pow_two, jacobiSym.mul_left] at hs
      have hprod : (jacobiSym (-30) p - 1)*(jacobiSym (-30) p + 1) = 0 := by
        linear_combination hs
      rcases mul_eq_zero.mp hprod with hz|hz
      · have hj := sub_eq_zero.mp hz
        exact Or.inr ⟨hj, (split p hp hlarge hj).2⟩
      · have hj : jacobiSym (-30) p = -1 := by omega
        exact Or.inl ⟨hj, prime_U_inert hp hlarge (inert p hp hlarge hj)⟩
    · have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have : p = 7 := by omega
      subst p
      exact Or.inl ⟨t1_small_prime_values.2.2.1, U_seven_mod_fortynine⟩
  · intro p hp ho
    apply prime_V_from_jets hd hcurve _ (fun q hq h hj => (split q hq h hj).1) inert hp ho
    intro q hq h
    letI : Fact q.Prime := ⟨hq⟩
    exact double_wronskian_at36 q h (hW q hq h)

#print axioms sun_from_correspondences
end Q494
