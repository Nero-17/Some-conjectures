import Q494.SunFinal
import Q494.Trace67Pole

namespace Q494

theorem units64_reflect_units (p : ℕ) (hp : p.Prime) (hlt : 6 < p) :
    (∀ i < p, 0 < i → IsUnit (i : ZMod (p^2))) ∧
    (36 : ZMod (p^2)) * (36 : ZMod (p^2))⁻¹ = 1 ∧
    ∃ Q : ZMod (p^2), (36 : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2)) * Q := by
  letI : Fact p.Prime := ⟨hp⟩
  have small (i : ℕ) (hi : i < p) (hpos : 0 < i) : i.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hi)).symm
  have h36 : Nat.Coprime 36 p := by
    change Nat.Coprime (6^2) p
    exact (small 6 (by omega) (by decide)).pow_left 2
  refine ⟨fun i hi hpos => ?_, ?_, ?_⟩
  · exact (ZMod.unitOfCoprime i ((small i hi hpos).pow_right 2)).isUnit
  · apply ZMod.mul_inv_of_unit
    have h : IsUnit ((36 : ℕ) : ZMod (p^2)) := (ZMod.unitOfCoprime 36 (h36.pow_right 2)).isUnit
    simpa using h
  · have hn : (36 : ZMod p) ≠ 0 := by
      have h : IsUnit ((36 : ℕ) : ZMod p) := (ZMod.unitOfCoprime 36 h36).isUnit
      simpa using h.ne_zero
    have hd : (p : ℤ) ∣ (36 : ℤ)^(p-1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one hn)
    obtain ⟨q, hq⟩ := hd
    refine ⟨q, ?_⟩
    have h := congrArg (fun x : ℤ => (x : ZMod (p^2))) hq
    dsimp only at h
    push_cast at h
    linear_combination h

end Q494


namespace Q494
open PowerSeries

set_option maxHeartbeats 2600000 in
theorem units64_jet50_hw {p : ℕ} [Fact p.Prime] (hp : 6 < p) (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*X)*(1+4*X)) (hcZ : constantCoeff s = 1) :
    let f := PowerSeries.mk (franelCoeff (p^2))
    let g := PowerSeries.mk (logCoeff (p^2))
    X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
      PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f := by
  refine digit_trace_wr p (by omega) (PowerSeries.map (Int.castRingHom (ZMod (p^2))) s) ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hcZ, map_one]
  · rw [← map_pow, hsZ]
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, PowerSeries.map_X, franelD]
    ring

end Q494


namespace Q494.Modular
open Filter Function.Periodic UpperHalfPlane Polynomial
open scoped Topology
theorem units64_digit_symm_principal (p : ℕ) [Fact p.Prime] (hp : 6 < p) (j : ℕ)
    (hf : (fun z : ℍ => Eta.actualX (z : ℂ) ^ (p+1) *
      ((∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) (z : ℂ)))).coeff j))
        ∈ modularPlus principalGroup)
    (hx : (fun z : ℍ => Eta.actualX (z : ℂ)) ∈ modularPlus principalGroup) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2*p ∧ ∀ z : ℍ, Eta.actualX (z : ℂ) ^ (p+1) *
      ((∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) (z : ℂ)))).coeff j) =
        P.eval (Eta.actualX (z : ℂ)) := by
  have hg := digit_growth p (by omega) (sunH sunU) Eta.XCert.sunH_limit
    (fun z : ℍ => (z : ℂ)) digit_principal_q (fun z => digit_principal_ne (z : ℂ))
  obtain ⟨c,hc⟩ := digit_growth_symm p (by omega) (fun z : ℍ => qParam 1 (z : ℂ))
    (fun z => Eta.actualX (z : ℂ)) (fun z i => traceRoot p (sunH sunU) (hecke p i) (z : ℂ))
    digit_principal_q (Eta.XCert.sunX_limit _ digit_principal_q) hg.1 hg.2 j
  exact digit_principal_of_limit _ hf hx (2*p) c hc

end Q494.Modular


namespace Q494.Modular
theorem units64_trace_coeff_specialize {p : ℕ} (hp : p.Prime) (h : 6 < p)
    (b : ℕ → ℤ) (hb : ∀ n < p, (b n : ZMod (p^2)) =
      franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n) :
    ((∑ n ∈ Finset.range p, b n * 36^(p-1-n) : ℤ) : ZMod (p^2)) =
    (36 : ZMod (p^2))^(p-1) *
      (franelJet (p^2) p 0 franelCoeff - (p : ZMod (p^2))*franelJet (p^2) p 0 logCoeff) := by
  have hv := (units64_reflect_units p hp h).2.1
  simp only [franelJet, pow_zero, one_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have he : (36 : ZMod (p^2))^(p-1) * (36⁻¹ : ZMod (p^2))^n =
      (36 : ZMod (p^2))^(p-1-n) := by
    calc
      _ = (36 : ZMod (p^2))^(p-1-n+n) * (36⁻¹ : ZMod (p^2))^n := by
        rw [Nat.sub_add_cancel (by omega : n ≤ p-1)]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
  rw [hb n hn', ← he]
  ring

end Q494.Modular
namespace Q494.Modular
open Polynomial

def UnitTrace64 (p : ℕ) [Fact p.Prime] (H : ℂ → ℂ) : Prop :=
  ∃ (B : ℤ) (E : Polynomial cmSixRing),
    (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C (B : ℂ) * X^p + C ((p : ℂ)^2) * E.map cmSixRing.subtype ∧
    (∑ i : Option (ZMod p), traceRoot p H (hecke p i) (cmRadical/10)) = (B : ℂ) ∧
    (B : ZMod (p^2)) = (U p : ZMod (p^2))

theorem any_unit64 {R : Type*} [CommRing R] (p : ℕ) (B : ℤ)
    (E : Polynomial cmSixRing) (f : cmSixRing →+* R) (z : R) (hz : IsUnit z)
    (he : z^(p+1) - (B : R)*z^p + (p : R)^2 * (E.map f).eval z = 0) :
    (p : R)^2 ∣ z - (B : R) := by
  obtain ⟨w,hw⟩ := (hz.pow p).exists_right_inv
  refine ⟨-((E.map f).eval z * w), ?_⟩
  linear_combination w * he - (z - (B : R)) * hw

end Q494.Modular

namespace Q494.Modular
open Polynomial

set_option maxHeartbeats 1600000 in
theorem units64_split_from_complex_trace {p : ℕ} [Fact p.Prime] (h : 6 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ) (w : PowerSeries ℤ)
    (htrace : (∑ i ∈ Finset.range p,
      PowerSeries.C (A i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (t^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * PowerSeries.X^p * u * w)))
    (B : PowerSeries (ZMod (p^2)))
    (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) t = B)
    (hu : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2))))
    (hv : PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      PowerSeries.subst (PowerSeries.X^p) (B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2)))) = 1)
    (hlog : ∀ Q : PowerSeries (ZMod (p^2)), PowerSeries.constantCoeff Q = 0 →
      PowerSeries.subst Q (PowerSeries.X*B) = PowerSeries.X → PowerSeries.subst (PowerSeries.X*B) Q = PowerSeries.X →
      PowerSeries.X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (PowerSeries.subst Q B) +
        PowerSeries.subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))))
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)
    (hexp : ∀ j < p, let f := traceAtPowerHom (by omega : 0 < p)
            cuspSubst (PowerSeries.X^p) h0 (∑ i ∈ Finset.range (N j),
              PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
              (f t)^(p-1) * ((C (f (PowerSeries.X^(p-1))) -
                C (f (u*v)) * X) *
                (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
                  regularRotation p ζ r i) * X))).coeff (p+1-j))
    (hsum : (∑ i : Option (ZMod p), traceRoot p H (hecke p i) (cmRadical/10)) =
      (36 : ℂ)^(p-1) * (∑ n ∈ Finset.range p, A n * ((36 : ℂ)⁻¹)^n))
    (he : (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C ((36 : ℂ)^(p-1) * (∑ n ∈ Finset.range p, A n * ((36 : ℂ)⁻¹)^n)) * X^p +
      ∑ i ∈ Finset.range p, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i) :
    UnitTrace64 p H := by
  obtain ⟨c,hc,hb,_⟩ := CurveJet.digit_trace_integral p (by omega) A t u v w ht htrace B hB hu hv hlog
  rw [← digit_trace_eval p A c hc] at he
  obtain ⟨E,hE⟩ := cm_laurent_remainder p N a (Finset.range p) (by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact cusp_to_laurent (by omega : 1 < p) hz r u v t ht P hrot
      (p+1-j) (by omega) (N j) (a j) h0 (hexp j hj'))
  rw [hE] at he
  rw [← digit_trace_eval p A c hc] at hsum
  refine ⟨_, E, he, hsum, ?_⟩
  obtain ⟨hu36,h36,_⟩ := units64_reflect_units p (Fact.out : p.Prime) h
  rw [U_jet_reflection p hu36 h36]
  exact units64_trace_coeff_specialize Fact.out h c hb

end Q494.Modular

namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]
set_option maxHeartbeats 1600000 in
theorem units64_split_from_hecke_functions {p : ℕ} [Fact p.Prime] (h : 6 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (B : PowerSeries (ZMod (p^2)))
    (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) t = B)
    (hu : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2))))
    (hv : PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      PowerSeries.subst (PowerSeries.X^p) (B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2)))) = 1)
    (hlog : ∀ Q : PowerSeries (ZMod (p^2)), PowerSeries.constantCoeff Q = 0 →
      PowerSeries.subst Q (PowerSeries.X*B) = PowerSeries.X → PowerSeries.subst (PowerSeries.X*B) Q = PowerSeries.X →
      PowerSeries.X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (PowerSeries.subst Q B) +
        PowerSeries.subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))))
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)

    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val))
    (htr : T^(p-1)*(∑ i, roots i) = ∑ n ∈ Finset.range p, c (A n)*T^n)
    (hlow : ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (N j), c (a j i) * T^i)
    (ev : D →+* ℂ) (hevc : ∀ x, ev (c x) = x) (hevt : ev T = (36 : ℂ)⁻¹)
    (hevr : ∀ i, ev (roots i) = traceRoot p H (hecke p i) (cmRadical/10)) :
    UnitTrace64 p H := by
  have htq := hecke_cusp_trace r u v t A hz h0 c T roots F G hg hc hT hinf hfin htr
  refine units64_split_from_complex_trace h H hh hs N a hz r u v t ht A (traceExtract p r)
    htq B hB hu hv hlog P hrot h0
    (hecke_cusp_low r u v t N a h0 c T roots F G hg hc hT hinf hfin hlow) ?_ ?_
  · have e := congrArg ev htr
    simp only [map_mul, map_pow, map_sum, hevc, hevr, hevt] at e
    rw [← e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (36 : ℂ) ≠ 0),
      one_pow, one_mul]
  apply cm_complex_product _ A N a (ev T) hevt
  · have e := congrArg ev htr
    simpa only [map_mul, map_pow, map_sum, hevc, hevr] using e
  · intro j hj
    have e := congrArg ev (hlow j hj)
    rw [map_mul, map_pow, product_coeff_map] at e
    simpa only [map_sum, map_mul, map_pow, hevc, hevr] using e

end Q494.Modular

namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3800000 in
theorem units64_prime_from_hecke_functions {p : ℕ} [Fact p.Prime] (h : 6 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hphi : ∀ x y : LaurentSeries ℂ,
      ((PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t : PowerSeries ℂ) : LaurentSeries ℂ)*x = 1 →
      ((PowerSeries.subst (PowerSeries.X^3) (PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t) :
        PowerSeries ℂ) : LaurentSeries ℂ)*y = 1 → Newton.phi x y = 0)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))


    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val))
    (htr : T^(p-1)*(∑ i, roots i) = ∑ n ∈ Finset.range p, c (A n)*T^n)
    (hlow : ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (N j), c (a j i) * T^i)
    (ev : D →+* ℂ) (hevc : ∀ x, ev (c x) = x) (hevt : ev T = (36 : ℂ)⁻¹)
    (hevr : ∀ i, ev (roots i) = traceRoot p H (hecke p i) (cmRadical/10)) :
    UnitTrace64 p H := by
  let B := PowerSeries.map (Int.castRingHom (ZMod (p^2))) t
  let R := PowerSeries.map (Int.castRingHom (ZMod (p^2))) s
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : p ≠ 0)]
  have htq := hecke_cusp_trace r u v t A hz h0 c T roots F G hg hc hT hinf hfin htr
  obtain ⟨hu,hv⟩ := CurveJet.cast_integral_pair p (by omega) t u v B rfl huZ hvZ
  obtain ⟨hR,hR0,hparam⟩ := CurveJet.cast_param p t s B R rfl rfl hsZ hcZ hparamZ
  have hb : PowerSeries.constantCoeff B = 1 := by
    unfold B
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht, map_one]
  have hlog : ∀ Q : PowerSeries (ZMod (p^2)), PowerSeries.constantCoeff Q = 0 →
      PowerSeries.subst Q (PowerSeries.X*B) = PowerSeries.X → PowerSeries.subst (PowerSeries.X*B) Q = PowerSeries.X →
      PowerSeries.X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (PowerSeries.subst Q B) +
        PowerSeries.subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))) := by
    intro Q hq hqt hqt'
    refine digit_log_of_wr p _ _ R _ ?_ hR0 (cusp_param_inverse B Q _ R hb hq hqt hqt' hparam) hw
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [franelCoeff]
  exact units64_split_from_hecke_functions h H hh hs N a hz r u v t ht A B rfl hu hv hlog
      P hrot h0 c T roots F G hg hc hT hinf hfin htr hlow ev hevc hevt hevr

end Q494.Modular

namespace Q494.Modular
open Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem units64_prime_from_hecke_regular {p : ℕ} [Fact p.Prime] (h : 6 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hphi : ∀ x y : LaurentSeries ℂ,
      ((PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t : PowerSeries ℂ) : LaurentSeries ℂ)*x = 1 →
      ((PowerSeries.subst (PowerSeries.X^3) (PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t) :
        PowerSeries ℂ) : LaurentSeries ℂ)*y = 1 → Newton.phi x y = 0)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))


    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    (hlow : ∀ j < p, ∀ k, f k^(p-1)*(∏ i, (X - C (g i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * (f k)^i)
    (j : ι) (hevt : f j = (36 : ℂ)⁻¹)
    (hevr : ∀ i, g i j = traceRoot p H (hecke p i) (cmRadical/10)) :
    UnitTrace64 p H := by
  obtain ⟨T,roots,hT,hi,hf,htr',hlow',heT,her⟩ :=
    hecke_functions_of_regular hq hn N a ζ r u v t A f g htreg hinf hfin htr hlow
  exact units64_prime_from_hecke_functions h H hh hs N a hz r u v t ht A huZ hvZ s hsZ hcZ hparamZ
    hphi hw P hrot (scalar hq) T roots (F hq) G injective_G (F_scalar hq) hT hi hf htr'
    hlow' (ev hq hn j) (ev_scalar hq hn j) ((heT j).trans hevt) (fun i => (her i j).trans (hevr i))

end Q494.Modular

namespace Q494.Modular
open Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem units64_split50_actual {p : ℕ} [Fact p.Prime] (h : 6 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hphi : ∀ x y : LaurentSeries ℂ,
      ((PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t : PowerSeries ℂ) : LaurentSeries ℂ)*x = 1 →
      ((PowerSeries.subst (PowerSeries.X^3) (PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t) :
        PowerSeries ℂ) : LaurentSeries ℂ)*y = 1 → Newton.phi x y = 0)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (hf : ∀ k, f k = sunT sunU (τ k))
    (hg : ∀ i k, g i k = traceRoot p (sunH sunU) (hecke p i) (τ k))
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    (hlow : ∀ j < p, ∀ k, f k^(p-1)*(∏ i, (X - C (g i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * (f k)^i)
    (j : ι) (hj : τ j = cmRadical/10) :
    UnitTrace64 p (sunH sunU) := by
  obtain ⟨he,hh⟩ := sun_cm_values_of_equation (cubic_correspondence hrw cmTau cmTau_im_pos)
  obtain ⟨P,hP⟩ := hecke_rotation_integral (by omega : 1 < p) hz r
  refine units64_prime_from_hecke_regular h (sunH sunU) hh
    (sun_actual_cm_sign hrw (Fact.out : p.Prime).pos) N a hz r u v t ht A huZ hvZ s
    hsZ hcZ hparamZ hphi hw P hP hq hn f g htreg hinf hfin htr hlow j ?_ ?_
  · rw [hf j,hj,he]
  · intro i
    rw [hg i j,hj]

end Q494.Modular


namespace Q494.Modular
open UpperHalfPlane Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem units64_split50_principal {p : ℕ} [Fact p.Prime] (h : 6 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    (hn10 : ¬ (p : ℤ) ∣ 10)
    (hz0 : ∀ w : ℂ, 0 < w.im → actualX w = 0 → sunTheta sunU w = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (ha : ∀ j : ℕ, ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => actualX w ^ (p+1) * (sunHeckeProduct p w).coeff j) z)
    (hzX : ∃ w : ℍ, actualX (w : ℂ) = 0)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (hti : t * XCert.integralX = 1)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (hf : ∀ k, f k = sunT sunU (τ k))
    (hg : ∀ i k, g i k = traceRoot p (sunH sunU) (hecke p i) (τ k))
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (hup : ∀ k, 0 < (τ k).im) (hnx : ∀ k, actualX (τ k) ≠ 0)
    (j : ι) (hj : τ j = cmRadical/10) :
    UnitTrace64 p (sunH sunU) := by
  obtain ⟨P,hd,he⟩ := trace67_principal p (by omega)
    (sun_trace_mem hrw p hn10 hz0 hi) (principal_actual_mem hrw)
  obtain ⟨w,hw0⟩ := hzX
  have h0 : P.eval 0 = 0 := by
    have e := he w
    rw [hw0, zero_mul] at e
    exact e.symm
  choose Q hdQ heQ using fun n : ℕ => units64_digit_symm_principal p h n
    (sun_coeff_mem hrw p hn10 n (ha n)) (principal_actual_mem hrw)
  refine units64_split50_actual h hrw (fun _ => 2*p+1) (fun n i => (Q n).coeff (2*p-i))
    hz r u v t ht (fun i => P.coeff (p-i)) huZ hvZ s hsZ hcZ hparamZ
    (XCert.actual_phi (phi_triple hrw) t hti) hw hq hn τ f g hf hg htreg hinf hfin ?_ ?_ j hj
  · intro k
    simp only [hf, hg]
    exact sun_reverse_trace (Fact.out : p.Prime).pos hd h0 (hnx k) (he ⟨τ k,hup k⟩)
  · intro n _ k
    simp only [hf, hg]
    exact sun_reverse_coeff (Fact.out : p.Prime).pos (hdQ n) (hnx k) (heQ n ⟨τ k,hup k⟩)

end Q494.Modular

namespace Q494.Modular
open UpperHalfPlane Q494.Eta Polynomial Filter Topology Q494.ParamGerm
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 280000
theorem units64_split50_modular {p : ℕ} [Fact p.Prime] (h : 6 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (hrw : Eta.RouseWebb ModularForm.eta ord)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (hti : t * XCert.integralX = 1)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (hq : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (τ : ι → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (hf : ∀ k, f k = sunT sunU (τ k))
    (hg : ∀ i k, g i k = traceRoot p (sunH sunU) (hecke p i) (τ k))
    (htreg : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (hup : ∀ k, 0 < (τ k).im) (hnx : ∀ k, actualX (τ k) ≠ 0)
    (j : ι) (hj : τ j = cmRadical/10) :
    UnitTrace64 p (sunH sunU) := by
  have hp := (Fact.out : p.Prime)
  have hn10 : ¬ (p : ℤ) ∣ 10 := by
    intro hd
    have hd' : p ∣ 10 := by exact_mod_cast hd
    have he := Nat.le_of_dvd (by decide : 0 < 10) hd'
    have hne : p ≠ 10 := by
      intro e
      rw [e] at hp
      norm_num at hp
    have hh : p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases hh with e | e | e <;> rw [e] at hd' <;> norm_num at hd'
  have hz0 : ∀ w : ℂ, 0 < w.im → actualX w = 0 → sunTheta sunU w = 0 := by
    intro w hw hx
    by_contra hn
    have ho := (sunTheta_reg w hw).analyticOrderAt_eq_zero.mpr hn
    rw [(sun_order_zero hrw hw hx).2] at ho
    norm_num at ho
  have hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z := by
    intro i w hw
    have hd : 0 < (hecke p i).det := by
      cases i <;> simp [hecke,Matrix.det_fin_two,hp.pos]
    simpa only [one_div] using sun_slash_inv_analytic hrw (hecke p i) w hd hw
  obtain ⟨w,hw',hw0⟩ := sun_onto hrw 0
  exact units64_split50_principal h hrw hn10 hz0 hi (sun_product_holo p hz0 hi)
    ⟨⟨w,hw'⟩, hw0⟩ hz r u v t ht hti huZ hvZ s hsZ hcZ hparamZ hw hq hn τ f g hf hg
    htreg hinf hfin hup hnx j hj

end Q494.Modular

namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert PowerSeries Filter Function
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000

private theorem units64_split56_rotation (u : PowerSeries ℤ) (hu : constantCoeff u = 1) :
    ∃ r : PowerSeries ℤ, u * (1 + X*r) = 1 := by
  have hi : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨w,hw⟩ := hi.exists_right_inv
  have hw0 := congrArg (constantCoeff (R := ℤ)) hw
  rw [map_mul, hu, one_mul, map_one] at hw0
  have hd : X ∣ w - 1 := by
    rw [← pow_one (X : PowerSeries ℤ)]
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hn0 : n = 0 := by omega
    rw [hn0, coeff_zero_eq_constantCoeff_apply, map_sub, hw0, map_one, sub_self]
  obtain ⟨r,hr⟩ := hd
  exact ⟨r, by rw [← hr, add_comm, sub_add_cancel, hw]⟩

theorem units64_split50_final {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (hrw : RouseWebb ModularForm.eta ord) {e : PowerSeries ℤ} (a : CuspIntData e)
    (he : e * etaB = etaA) (hF : a.F = PowerSeries.mk franelFourth)
    (hΘ : (sunTheta sunU, PowerSeries.map (Int.castRingHom ℂ) (subst (X*a.B) a.F)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (ht : (sunT sunU, PowerSeries.map (Int.castRingHom ℂ) (X*a.B)) ∈
      ParamGerm.ring (comap Complex.im atTop) (Periodic.qParam 1))
    (p : ℕ) [Fact p.Prime] (hp : 6 < p) :
    UnitTrace64 p (sunH sunU) := by
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨τ,hup,hnx,⟨j,hj⟩,hq,hn,hτ⟩ := split50_path hrw hp0
  obtain ⟨v,hv,_⟩ := jet50_inverse a hp0
  have hz : constantCoeff (X*a.B) = 0 := by simp
  have hu : constantCoeff (a.B * subst (X*a.B) a.F) = 1 := by
    rw [map_mul, a.b0, one_mul, ← cuspSubst_apply _ hz]
    exact cusp_const_subst _ hz _ a.f0
  obtain ⟨r,hr⟩ := units64_split56_rotation _ hu
  obtain ⟨ζ,hζ,htreg,hinf,hfin⟩ := jet56_actual a hΘ ht p τ hτ hup v hv r hr hnx
  exact units64_split50_modular hp hrw hζ r (a.B * subst (X*a.B) a.F) v a.B a.b0
    (curve50_eta_inverse a he) (by rw [hF]) hv a.S a.hs a.s0
    (by rw [← hF]; exact a.hdelta) (units64_jet50_hw hp a.S a.hs a.s0) hq hn τ
    (fun k => sunT sunU (τ k)) (fun i k => traceRoot p (sunH sunU) (hecke p i) (τ k))
    (fun _ => rfl) (fun _ _ => rfl) htreg hinf hfin hup hnx j hj

#print axioms units64_split50_final
end Q494.Modular


namespace Q494.Modular
open Q494.Eta Q494.Eta.XCert
theorem sun_unit_trace64 {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    UnitTrace64 p (sunH sunU) := by
  obtain ⟨e,he,⟨a⟩⟩ := eta50_actual
  exact units64_split50_final h a he (sun_identify_coefficients a (transfer56_join a he h))
    (eta56_theta_mem a he) (curve50_t_mem a he) p (by
      have hn : p ≠ 6 := by
        intro heq
        have hp' := (Fact.out : p.Prime)
        rw [heq] at hp'
        norm_num at hp'
      omega)

#print axioms sun_unit_trace64
end Q494.Modular
namespace Q494.Modular
open Q494.Eta Polynomial

theorem sun_any_unit_root64 {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    ∃ (B : ℤ) (P : Polynomial cmSixRing),
      (∑ i : Option (ZMod p), traceRoot p (sunH sunU) (hecke p i) (cmRadical/10)) = (B : ℂ) ∧
      (B : ZMod (p^2)) = (U p : ZMod (p^2)) ∧
      P.map cmSixRing.subtype =
        ∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) (cmRadical/10))) ∧
      ∀ (R : Type*) [CommRing R] (f : cmSixRing →+* R) (z : R),
        IsUnit z → (P.map f).eval z = 0 → (p : R)^2 ∣ z - (B : R) ∧ (p : R)^2 ∣ z - (U p : R) := by
  obtain ⟨B,E,he,hsum,hB⟩ := sun_unit_trace64 h p hp
  refine ⟨B, X^(p+1) - C (B : cmSixRing)*X^p + C ((p : cmSixRing)^2)*E, hsum, hB, ?_, ?_⟩
  · rw [he]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    simp only [map_intCast, map_pow, map_natCast]
  · intro R _ f z hz hr
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] at hr
    simp only [map_intCast f, map_pow f, map_natCast f,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hr
    have hd : ((p^2 : ℕ) : ℤ) ∣ B - U p := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, hB, sub_self]
    obtain ⟨k,hk⟩ := hd
    have hk' : (B : R) - (U p : R) = (p : R)^2 * (k : R) := by
      have e := congrArg (fun n : ℤ => (n : R)) hk
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using e
    obtain ⟨w,hw⟩ := any_unit64 p B E f z hz hr
    refine ⟨⟨w,hw⟩, w + (k : R), ?_⟩
    linear_combination hw + hk'

#print axioms sun_any_unit_root64
end Q494.Modular
