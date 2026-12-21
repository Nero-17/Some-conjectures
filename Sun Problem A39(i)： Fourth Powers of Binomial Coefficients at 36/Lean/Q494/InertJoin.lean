import Q494.T1Inert
import Q494.InertTail
import Q494.DoubleCast
import Q494.ReflectFull

namespace Q494

variable {p : ℕ} [Fact p.Prime]

theorem inert_frobenius {K : Type*} [Field K] [CharP K p]
    (φ : ZMod p →+* K) (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (r : K) (hr : r^2 = -30) : r^p = -r := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have he : (-30 : ZMod p)^(p/2) = -1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hj
    rw [← jacobiSym.legendreSym.to_jacobiSym] at h
    dsimp only at h
    rw [legendreSym.eq_pow] at h
    push_cast at h
    exact h
  have hk := congrArg φ he
  rw [map_pow, map_neg, map_ofNat, map_neg, map_one] at hk
  calc
    r^p = r^(2*(p/2)+1) := by congr 1; omega
    _ = -r := by rw [pow_succ, pow_mul, hr, hk, neg_one_mul]

theorem inert_reduction_sum {K : Type*} [Field K] (φ : ZMod p →+* K) :
    φ (doubleRed p (franelJet (p^2) p 0 franelCoeff)) =
      ∑ n ∈ Finset.range p, φ (franelCoeff p n) *
        (φ (doubleRed p ((36 : ZMod (p^2))⁻¹)))^n := by
  simp only [franelJet, franelCoeff, pow_zero, one_mul, map_sum, map_mul, map_pow, map_natCast]

def InertHeckeInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (φ : ZMod p →+* K) (r : K)
      (roots : Fin 32 → K) (i : Fin 32),
    let a := φ (doubleRed p ((36 : ZMod (p^2))⁻¹))
    r^2 = -30 ∧
    roots i = (31 : K)^(p-1) / (1+r)^(2*(p-1)) *
      (∑ n ∈ Finset.range (3*(p-1)/4+1), φ (franelCoeff p n) * a^n) ∧
    (∏ j, (Polynomial.X - Polynomial.C (roots j))) =
      (Polynomial.X - Polynomial.C (∑ n ∈ Finset.range p, φ (franelCoeff p n) * a^n))^32

theorem inert_jet_zero (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (hi : InertHeckeInput p) :
    doubleRed p (franelJet (p^2) p 0 franelCoeff) = 0 := by
  obtain ⟨K,inst,ch,φ,r,roots,i,hr,he,hpoly⟩ := hi
  letI : Field K := inst
  letI : CharP K p := ch
  apply φ.injective
  rw [map_zero, inert_reduction_sum]
  exact inert_vanish_of_polynomial hp hr (inert_frobenius φ hp hj r hr)
    (inert_truncation p φ _) roots i he hpoly

end Q494
