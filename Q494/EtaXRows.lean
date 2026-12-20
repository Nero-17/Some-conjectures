import Q494.EtaXUnit
import Q494.EtaXShift

namespace Q494.Eta.PhiCert
open Q494.Eta.XCert

variable {R : Type*} [CommRing R] (w z : R)

def etaRow (d j : ℕ) (r : R) : Prop :=
  let q := w^j * z^d
  let a := (eulerValue q 1 * eulerValue q 2)^2
  let b := (eulerValue q 5 * eulerValue q 10)^2
  w^j * r * (a*b) = a^2 + 6*q*(a*b) + 25*q^2*b^2

theorem row_from_products (hw : w^2+w+1=0) (hz : z^13=0)
    (d j : ℕ) (hd : d ≠ 0) (r : R) (hr : etaRow w z d j r)
    (he : evalRow w z (series d j) = w^(2*j) * evalInt (w^j * z^d) qX) :
    r = evalRow w z (series d j) := by
  have hq : (w^j*z^d)^13 = 0 := by
    rw [mul_pow, ← pow_mul z d 13, Nat.mul_comm d 13, pow_mul z 13 d, hz,
      zero_pow hd, mul_zero]
  have hw3 : w^3=1 := by linear_combination (w-1)*hw
  have hu : w^(2*j)*w^j = 1 := by
    rw [← pow_add, show 2*j+j=3*j by omega, pow_mul, hw3, one_pow]
  have heq := qX_from_eta _ hq (w^j*r) _ _ rfl rfl hr
  rw [he, ← heq, ← mul_assoc, hu, one_mul]

theorem five_rows (hw : w^2+w+1=0) (hz : z^13=0) (x a b c d : R)
    (hx : etaRow w z 3 0 x) (ha : etaRow w z 9 0 a)
    (hb : etaRow w z 1 0 b) (hc : etaRow w z 1 1 c) (hd : etaRow w z 1 2 d) :
    x = evalRow w z (series 3 0) ∧ a = evalRow w z (series 9 0) ∧
    b = evalRow w z (series 1 0) ∧ c = evalRow w z (series 1 1) ∧
    d = evalRow w z (series 1 2) :=
  ⟨row_from_products w z hw hz 3 0 (by decide) x hx (evalRow_series_3_0 w z hw hz),
   row_from_products w z hw hz 9 0 (by decide) a ha (evalRow_series_9_0 w z hw hz),
   row_from_products w z hw hz 1 0 (by decide) b hb (evalRow_series_1_0 w z hw hz),
   row_from_products w z hw hz 1 1 (by decide) c hc (evalRow_series_1_1 w z hw hz),
   row_from_products w z hw hz 1 2 (by decide) d hd (evalRow_series_1_2 w z hw hz)⟩

end Q494.Eta.PhiCert
