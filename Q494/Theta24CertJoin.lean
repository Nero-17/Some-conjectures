import Q494.Theta24CertEuler
import Q494.Theta24CertDelta

namespace Q494.Eta.Theta24Cert

variable {R : Type*} [CommRing R] {q : R}

def prodEuler (q : R) (m : ℕ) : R :=
  ∏ i ∈ Finset.range 19, (1 - q ^ (m * (i + 1)))

private theorem eval_cleared (hq : q^19 = 0) (δ : R →+ R)
    (hm : ∀ x y, δ (x*y) = δ x * y + x * δ y) (hd : δ q = q)
    (u v : List ℤ) (h : cleared u v) :
    (eval q u * eval q v - δ (eval q u) * eval q v + eval q u * δ (eval q v))^4 =
      ((eval q u ^ 2 + 6*q*(eval q u * eval q v) + 25*q^2*eval q v ^ 2) *
        (eval q u * eval q v))^3 := by
  unfold cleared at h
  have he := congrArg (eval q) h
  simp only [square, eval_conv hq, eval_add, eval_sub, eval_scale, eval_shift hq,
    eval_delta hq δ hm hd, Int.cast_ofNat] at he
  calc
    _ = ((eval q u * eval q v - δ (eval q u) * eval q v +
        eval q u * δ (eval q v)) * (eval q u * eval q v - δ (eval q u) * eval q v +
        eval q u * δ (eval q v))) ^ 2 := by ring
    _ = _ := by rw [pow_two, he]; ring

theorem theta24_cleared (hq : q^19 = 0) (δ : R →+ R)
    (hm : ∀ x y, δ (x*y) = δ x * y + x * δ y) (hd : δ q = q)
    (a b : R) (ha : a = (prodEuler q 1 * prodEuler q 2)^2)
    (hb : b = (prodEuler q 5 * prodEuler q 10)^2) :
    (a*b - δ a*b + a*δ b)^4 = ((a^2 + 6*q*(a*b) + 25*q^2*b^2)*(a*b))^3 := by
  have hn : eval q numerator = a := by
    rw [ha]
    simp only [numerator, square, eval_conv hq, eval_euler hq, prodEuler, pow_two]
  have hd' : eval q denominator = b := by
    rw [hb]
    simp only [denominator, square, eval_conv hq, eval_euler hq, prodEuler, pow_two]
  have h := eval_cleared hq δ hm hd numerator denominator rows
  rw [hn, hd'] at h
  exact h

end Q494.Eta.Theta24Cert
