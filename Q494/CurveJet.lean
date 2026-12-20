import Q494.PrimeJoin
import Q494.DiagonalDerivative

namespace Q494
namespace CurveJet
variable {S : Type*} [CommRing S] {p : ℕ}
    (ι : ZMod (p^2) →+* S) (ev : S →+* ZMod (p^2)) (d : S →+ ZMod (p^2))
    (leibniz : ∀ u v, d (u * v) = d u * ev v + ev u * d v)

def trunc (f : (k : ℕ) → ℕ → ZMod k) (x : S) : S :=
  ∑ n ∈ Finset.range p, ι (f (p^2) n) * x^n

theorem eval_const [NeZero p] (a : ZMod (p^2)) : ev (ι a) = a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
  exact ZMod.natCast_zmod_val a

include leibniz in
theorem deriv_one : d 1 = 0 := by
  have h := leibniz 1 1
  simpa using h.symm

include leibniz in
theorem deriv_nat (n : ℕ) : d (n : S) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, deriv_one ev d leibniz, add_zero]

include leibniz in
theorem deriv_const [NeZero p] (a : ZMod (p^2)) : d (ι a) = 0 := by
  rw [← ZMod.natCast_zmod_val a, map_natCast, deriv_nat ev d leibniz]

theorem eval_trunc [NeZero p] (x : S) (hx : ev x = 36⁻¹)
    (f : (k : ℕ) → ℕ → ZMod k) :
    ev (trunc ι f x) = franelJet (p^2) p 0 f := by
  simp [trunc, franelJet, eval_const ι ev, hx]

include leibniz in
theorem deriv_trunc [NeZero p] (x : S) (hx : ev x = 36⁻¹)
    (s : ZMod (p^2)) (hdx : d x = s * ev x) (f : (k : ℕ) → ℕ → ZMod k) :
    d (trunc ι f x) = s * franelJet (p^2) p 1 f := by
  have hpow (n : ℕ) : d (x^n) = s * n * ev x ^ n := by
    induction n with
    | zero => simp [deriv_one ev d leibniz]
    | succ n ih =>
      rw [pow_succ x n, leibniz, ih, map_pow, hdx, Nat.cast_succ, pow_succ (ev x) n]
      ring
  unfold trunc franelJet
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [leibniz, deriv_const ι ev d leibniz, eval_const ι ev, hpow, hx, pow_one]
  ring

include leibniz in
theorem of_transport [NeZero p] (x y R Cs : S) (Q C : ZMod (p^2))
    (hx : ev x = 36⁻¹) (hy : ev y = 36⁻¹) (hdx : d x = ev x) (hdy : d y = - ev y)
    (ht : trunc ι franelCoeff y =
      R * (trunc ι franelCoeff x + (p : S) * Cs * trunc ι logCoeff x))
    (hC : 2 * C = -1) (hCs : (p : ZMod (p^2)) * ev Cs = (p : ZMod (p^2)) * C)
    (hdCs : (p : ZMod (p^2)) ∣ d Cs)
    (hR : ev R = 1 - (p : ZMod (p^2)) * Q * C)
    (hdR : d R = ev R * ((p : ZMod (p^2)) * ev Cs - C)) : WeightedJet p := by
  have da := deriv_trunc ι ev d leibniz x hx 1 (by rw [one_mul, hdx]) franelCoeff
  have db := deriv_trunc ι ev d leibniz x hx 1 (by rw [one_mul, hdx]) logCoeff
  have dy := deriv_trunc ι ev d leibniz y hy (-1) (by rw [neg_one_mul, hdy]) franelCoeff
  have h := weighted_of_curve_transport ev d leibniz (p : S)
    (trunc ι franelCoeff x) (trunc ι franelCoeff y) (trunc ι logCoeff x) R Cs
    (p : ZMod (p^2)) Q C (by rw [← Nat.cast_pow, ZMod.natCast_self])
    (map_natCast ev p) (deriv_nat ev d leibniz p) ht
    (by rw [eval_trunc ι ev x hx, eval_trunc ι ev y hy])
    (by rw [da, dy, neg_one_mul, one_mul]) hC hCs hdCs hR hdR
  simpa only [WeightedJet, da, db, one_mul, eval_trunc ι ev x hx] using h

end CurveJet
end Q494
