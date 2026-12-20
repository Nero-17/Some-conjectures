import Q494.ModularReverse
import Q494.ModularIndex

namespace Q494.Modular
open Polynomial

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]

theorem product_coeff_map {ι : Type*} [Fintype ι] (f : A →+* S)
    (r : ι → A) (j : ℕ) :
    f ((∏ i, (X - C (r i))).coeff j) = (∏ i, (X - C (f (r i)))).coeff j := by
  rw [← Polynomial.coeff_map]
  have he : (∏ i, (X - C (r i))).map f = ∏ i, (X - C (f (r i))) := by
    change (Polynomial.mapRingHom f) (∏ i, (X - C (r i))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact show (X - C (r i)).map f = _ by rw [Polynomial.map_sub, map_X, map_C]
  rw [he]

theorem cleared_coeff_map {p : ℕ} [Fact p.Prime]
    (f : A →+* S) (g : R →+* S) (r : Option (ZMod p) → A)
    (q x : R) (b : ℕ → R) (hinf : g q * f (r none) = g x)
    (hb : ∀ i, f (r (some i)) = g (b i.val)) (j : ℕ) (hj : j < p) :
    g q * f ((∏ i, (X - C (r i))).coeff j) =
      g (((C q - C x * X) * (∏ i ∈ Finset.range p, (1 - C (b i) * X))).coeff (p+1-j)) := by
  have hc : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card]
  rw [product_coeff_map, reverse_product_coeff (fun i => f (r i)) j (by rw [hc]; omega),
    hc, ← coeff_C_mul, Fintype.prod_option, ← mul_assoc, mul_sub, mul_one,
    ← mul_assoc, ← map_mul, hinf, ← Polynomial.coeff_map]
  have e : (∏ i ∈ Finset.range p, (1 - C (b i) * X)).map g =
      ∏ i : ZMod p, (1 - C (f (r (some i))) * X) := by
    change (Polynomial.mapRingHom g) (∏ i ∈ Finset.range p, (1 - C (b i) * X)) = _
    rw [map_prod]
    simp_rw [hb]
    rw [prod_zmod_range (p := p) (fun i => 1 - C (g (b i)) * X)]
    apply Finset.prod_congr rfl
    intro i _
    change (1 - C (b i) * X).map g = _
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
  rw [Polynomial.map_mul, e, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]

end Q494.Modular

