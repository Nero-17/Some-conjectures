import Q494.Defs

namespace Q494

/-- In a square-zero thickening the diagonal transport and its derivative
give the weighted identity, with denominators cleared. -/
theorem diagonal_to_weighted {R : Type*} [CommRing R]
    (p Q A dA B dB : R) (hp : p^2 = 0)
    (hvalue : p * B = p * Q * A)
    (hderiv : -2 * dA = (1 - p) * A + (2 + p * Q) * dA - p * dB) :
    4 * (4 * dA + A) = p * (4 * A + 4 * dB + B) := by
  have hd : 4 * dA + A = p * (A + dB - Q * dA) := by
    linear_combination -hderiv
  have hz : p * (4 * dA + A) = 0 := by
    rw [hd, ← mul_assoc, ← pow_two, hp, zero_mul]
  linear_combination 4 * hd - Q * hz - hvalue

/-- The reflection identity after using the weighted calculation.
The factor from 36^(p-1) is kept on the reflection side. -/
theorem reflected_to_weighted {R : Type*} [CommRing R]
    (p Q A dA B dB V chi s10 : R) (hp : p^2 = 0)
    (hw : 4 * (4 * dA + A) = p * (4 * A + 4 * dB + B))
    (hb : p * (4 * A + 4 * dB + B) = 4 * p * chi)
    (hr : V = (1 + p * Q) * (-(4 * dA + A) + p * (4 * dB + B) + 4 * p * A) + 4 * p * s10) :
    4 * V = 4 * (p * (3 * chi + 4 * s10)) := by
  linear_combination 4 * hr - (1 + p * Q) * hw + 3 * hb +
    3 * Q * (4 * A + 4 * dB + B) * hp

def franelCoeff (m n : ℕ) : ZMod m :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod m)^4

def harmonicCoeff (m n : ℕ) : ZMod m :=
  ∑ j ∈ Finset.range n, ((j+1 : ℕ) : ZMod m)⁻¹

def logCoeff (m n : ℕ) : ZMod m :=
  4 * ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod m)^4 *
    (harmonicCoeff m n - harmonicCoeff m (n-j))

def franelJet (m p r : ℕ) (f : (k : ℕ) → ℕ → ZMod k) : ZMod m :=
  ∑ n ∈ Finset.range p, (n : ZMod m)^r * f m n * ((36 : ZMod m)⁻¹)^n

set_option maxHeartbeats 4000000 in
theorem real_jet_19 :
    franelJet 361 19 0 franelCoeff = 0 ∧
    franelJet 361 19 1 franelCoeff = 95 ∧
    franelJet 361 19 0 logCoeff = 114 ∧
    franelJet 361 19 1 logCoeff = 115 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem downstream_19 :
    (V 19 : ZMod 361) = 19 * (3 * 1 + 4 * (-1)) := by
  obtain ⟨ha, hd, hb, he⟩ := real_jet_19
  have hw := diagonal_to_weighted (R := ZMod 361) 19 137
    (franelJet 361 19 0 franelCoeff) (franelJet 361 19 1 franelCoeff)
    (franelJet 361 19 0 logCoeff) (franelJet 361 19 1 logCoeff)
    (by decide) (by rw [ha, hb]; decide) (by rw [hd, ha, he]; decide)
  have h := reflected_to_weighted 19 137 _ _ _ _ (V 19 : ZMod 361) 1 (-1)
    (by decide) hw (by rw [ha, he, hb]; decide)
    (by rw [ha, hd, he, hb]; decide +kernel)
  exact (show IsUnit (4 : ZMod 361) from
    IsUnit.of_mul_eq_one 271 (by decide)).mul_right_cancel h

end Q494
