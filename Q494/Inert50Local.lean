import Q494.T1InertGerm

namespace Q494.Modular
open Polynomial

theorem inert50_from_common_expansion {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {S : Subring ℂ} {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (f : S →+* K) (hrad : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^31) = 0)
    (h : ∀ j ∈ Finset.range 32,
      let d : PowerSeries S := 31^(p-1)
      cuspSubst (PowerSeries.X^31) h0 (∑ i ∈ Finset.range (n j),
        PowerSeries.C (a j i) * (PowerSeries.X *
          PowerSeries.map (Int.castRingHom ℂ) u)^i) =
      PowerSeries.map S.subtype (((∏ i, (C d * X - C (roots i))) -
        C (d^32) * (X - C A)^32).coeff j))
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : N (cmRadical/10) = Θ (cmRadical/10) ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (t (cmRadical/10)))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    (hprod : C ((31 : ℂ)^((p-1)*32)) *
      (∏ i : Option (ZMod 31), (X - C (slashEven (p-1) N (hecke 31 i)
        (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))) =
      C ((31 : ℂ)^((p-1)*32)) * (X - C (inertFranelValue p (t (cmRadical/10))))^32 +
        ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), a j i * (t (cmRadical/10))^i) * X^j) :
    InertHeckeInput p := by
  let r : S := ⟨cmRadical,hrad⟩
  have hs : r^2 = -30 := by
    apply S.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have h31 := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).2.2
  have hd : PowerSeries.map f ((31 : PowerSeries S)^(p-1)) = 1 := by
    rw [map_pow, map_ofNat]
    have he := congrArg (PowerSeries.C : K →+* PowerSeries K)
      (inert_factors31 (p := p) h31).1
    rwa [map_pow, map_ofNat, map_one] at he
  obtain ⟨E,hE,hf⟩ := inert_scaled_cusp f roots A _ hr hd u hu a n h0 h
    (⟨(36 : ℂ)⁻¹,hx⟩ : S)
  refine inert_from_kernel_product hp hj φ f hrad hx N (Θ (cmRadical/10))
    ((p-1)*32) E hf ht ?_ ?_ ?_ ?_
  · rw [hN, htcm]
  · have he := hlaw !![1,1;0,1] (by norm_num [InW10, Matrix.det_fin_two])
    have ht' (z : ℂ) : slashEven (p-1) N !![1,1;0,1] z = N (z+1) := by
      simp [slashEven, fracAct, rowValue, Matrix.det_fin_two]
    rw [ht'] at he
    exact he
  · exact hlaw !![1,0;10,1] (by norm_num [InW10, Matrix.det_fin_two])
  · rw [htcm] at hprod
    rw [hE]
    exact hprod

end Q494.Modular

namespace Q494.Modular
open Polynomial

theorem inert50_from_difference {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    {S : Subring ℂ} {K : Type} [Field K] [CharP K p] (φ : ZMod p →+* K)
    (f : S →+* K) (hrad : cmRadical ∈ S) (hx : (36 : ℂ)⁻¹ ∈ S)
    (roots : Option (ZMod 31) → PowerSeries S)
    (A : PowerSeries S)
    (hr : ∀ i, PowerSeries.map f (roots i) = PowerSeries.map f A)
    (u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (a : ℕ → ℕ → ℂ) (n : ℕ → ℕ)
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^31) = 0)
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : N (cmRadical/10) = Θ (cmRadical/10) ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (t (cmRadical/10)))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    {D : Type*} [CommRing D] (c : ℂ →+* D) (T B : D) (r : Option (ZMod 31) → D)
    (F : D →+* PowerSeries ℂ) (G : D →+* ℂ)
    (hc : ∀ z, F (c z) = PowerSeries.C z) (hc' : ∀ z, G (c z) = z)
    (hT : F T = cuspSubst (PowerSeries.X^31) h0
      (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u))
    (hT' : G T = t (cmRadical/10))
    (hB : F B = PowerSeries.map S.subtype A)
    (hB' : G B = inertFranelValue p (t (cmRadical/10)))
    (hR : ∀ i, F (r i) = PowerSeries.map S.subtype (roots i))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (h : inertDifference (31^(p-1)) r B =
      ∑ j ∈ Finset.range 32, C (∑ i ∈ Finset.range (n j), c (a j i)*T^i) * X^j) :
    InertHeckeInput p := by
  refine inert50_from_common_expansion hp hj φ f hrad hx roots A hr u hu a n h0 ?_
    Θ t N ht htcm hN hlaw ?_
  · intro j hj'
    have he := inertDifference_specialize F _ r B T c a n h
    simp only [map_pow, map_ofNat, hR, hB, hc, hT] at he
    have hconst (z : ℂ) : cuspSubst (PowerSeries.X^31) h0 (PowerSeries.C z) =
        PowerSeries.C z :=
      (PowerSeries.substAlgHom (R := ℂ) (PowerSeries.HasSubst.of_constantCoeff_zero h0)).commutes z
    change _ = PowerSeries.map S.subtype
      ((inertDifference (31^(p-1)) roots A).coeff j)
    rw [← Polynomial.coeff_map, inertDifference_map, map_pow, map_ofNat, he,
      inert_sum_coeff _ _ _ hj', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, hconst]
  · have he := inertDifference_specialize G _ r B T c a n h
    simp only [map_pow, map_ofNat, hR', hB', hc', hT'] at he
    rw [inertDifference_cm, ← pow_mul] at he
    exact (sub_eq_iff_eq_add'.mp he)

end Q494.Modular

namespace Q494.Modular
open Polynomial

theorem inert50_from_hecke_model {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (ζ : cmIntegralSix) (L W u : PowerSeries ℤ) (hu : PowerSeries.constantCoeff u = 1)
    (hL : L = 1 + (p : PowerSeries ℤ)*W)
    (V U : PowerSeries cmIntegralSix)
    (hA : PowerSeries.map (Int.castRingHom cmIntegralSix) L * U^(p-1) =
      inertFranelValue (3*(p-1)/4+1) V)
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : N (cmRadical/10) = Θ (cmRadical/10) ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (t (cmRadical/10)))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    {D : Type} [CommRing D] (c : ℂ →+* D) (T : D) (r : Option (ZMod 31) → D)
    (F : D →+* PowerSeries ℂ) (G : D →+* ℂ)
    (hc : ∀ z, F (c z) = PowerSeries.C z) (hc' : ∀ z, G (c z) = z)
    (hT : F T = inertAt31 (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u))
    (hT' : G T = t (cmRadical/10))
    (hV : F T = PowerSeries.map cmIntegralSix.subtype (inertAt31 V))
    (hR : ∀ i, F (r i) = PowerSeries.map cmIntegralSix.subtype (inertRootSeries p ζ L U i))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (P : Polynomial (Polynomial ℂ))
    (h : (∏ i, (C ((31 : D)^(p-1))*X - C (r i))) =
      P.map (Polynomial.eval₂RingHom c T)) :
    InertHeckeInput p := by
  obtain ⟨K,inst,ch,⟨f⟩⟩ := cmCyclotomicReduction p hp
  letI : Field K := inst
  letI : CharP K p := ch
  let φ := ZMod.castHom (dvd_refl p) K
  have hrad : cmRadical ∈ cmIntegralSix := cmSixRing_le_integral cmSixRadical.property
  have hx : (36 : ℂ)⁻¹ ∈ cmIntegralSix := by
    apply cmSixRing_le_integral
    have h6 : (6 : ℂ)⁻¹ ∈ cmSixRing := Subring.subset_closure (by simp)
    have he := cmSixRing.pow_mem h6 2
    rw [inv_pow, show (6 : ℂ)^2 = 36 by norm_num] at he
    exact he
  let b : cmIntegralSix := ⟨cmRadical,hrad⟩
  have hs : b^2 = -30 := by
    apply cmIntegralSix.subtype_injective
    rw [map_pow, map_neg, map_ofNat]
    exact cmRadical_sq
  have hk := congrArg f hs
  rw [map_pow, map_neg, map_ofNat] at hk
  have h31 := (inert_norm_factors hp hk (inert_frobenius φ hp hj _ hk)).2.2
  obtain ⟨a,n,he⟩ := inertDifference_of_product p r T c P h
  refine inert50_from_difference hp hj φ f hrad hx (inertRootSeries p ζ L U)
    (inertAt31 (inertFranelValue p V)) (inertRootSeries_map p φ f h31 ζ L W hL V U hA)
    u hu a n (by simp) Θ t N ht htcm hN hlaw c T (inertFranelValue p T) r F G
    hc hc' hT hT' ?_ ?_ hR hR' he
  · rw [inertFranelValue_map, inertFranelValue_map, inertFranelValue_map, hV]
  · rw [inertFranelValue_map, hT']

end Q494.Modular

namespace Q494.Modular
open PowerSeries

open Polynomial in
theorem inert50_from_analytic_roots {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (ζ : ℂ) (hζ : ζ ^ 31 = 1) (B W u : PowerSeries ℤ)
    (hu : constantCoeff u = 1) (hb : constantCoeff B = 1)
    (hL : B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u) =
      1 + (p : PowerSeries ℤ)*W)
    (Θ t N : ℂ → ℂ) (ht : Θ (cmRadical/10) ≠ 0) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : N (cmRadical/10) = Θ (cmRadical/10) ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (t (cmRadical/10)))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    {D : Type} [CommRing D] (c : ℂ →+* D) (T : D) (r : Option (ZMod 31) → D)
    (F : D →+* PowerSeries ℂ) (G : D →+* ℂ)
    (hc : ∀ z, F (c z) = PowerSeries.C z) (hc' : ∀ z, G (c z) = z)
    (hT : F T = inertAt31 (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) u))
    (hT' : G T = t (cmRadical/10))
    (hR : ∀ i, F (r i) * (inertAt31 (PowerSeries.map (Int.castRingHom ℂ) B))^(p-1) =
      (if i = none then (31 : PowerSeries ℂ)^(2*(p-1)) else 1) *
        inertBranch31 ζ i (PowerSeries.map (Int.castRingHom ℂ)
          (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))))
    (hR' : ∀ i, G (r i) = (31 : ℂ)^(p-1) *
      (slashEven (p-1) N (hecke 31 i) (cmRadical/10) / Θ (cmRadical/10) ^ (p-1)))
    (P : Polynomial (Polynomial ℂ))
    (h : (∏ i, (Polynomial.C ((31 : D)^(p-1))*Polynomial.X - Polynomial.C (r i))) =
      P.map (Polynomial.eval₂RingHom c T)) :
    InertHeckeInput p := by
  obtain ⟨v,hv⟩ := inverse_cusp_unit B hb
  let U := 1 + PowerSeries.X * v
  let L := B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u)
  let ζ' : cmIntegralSix := ⟨ζ,cmIntegralSix_root31 hζ⟩
  let e := PowerSeries.map (Int.castRingHom cmIntegralSix)
  refine inert50_from_hecke_model hp hj ζ' L W u hu hL (e (PowerSeries.X*u)) (e U)
    (inert_cusp_N_cast p B _ U hv) Θ t N ht htcm hN hlaw c T r F G hc hc' hT hT'
    ?_ ?_ hR' P h
  · unfold e
    rw [inert_map_at31, inert_map_int, map_mul, PowerSeries.map_X, hT]
  · intro i
    unfold e
    rw [inert_map_root, inert_map_int]
    exact inert_root_of_cleared p ζ L B U hv i (F (r i)) (hR i)

end Q494.Modular

namespace Q494.Modular
open Filter Topology Function Q494.ParamGerm Polynomial
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000

theorem inert50_from_germs {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (B u : PowerSeries ℤ)
    (hu : PowerSeries.constantCoeff u = 1) (hb : PowerSeries.constantCoeff B = 1)
    (hF : B = PowerSeries.subst (PowerSeries.X*u) (PowerSeries.mk franelFourth))
    (Θ t N : ℂ → ℂ) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : N (cmRadical/10) = Θ (cmRadical/10) ^ (p-1) *
      inertFranelValue (3*(p-1)/4+1) (t (cmRadical/10)))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      slashEven (p-1) N M (fracAct !![1,-3;0,31] (cmRadical/10)) =
      N (fracAct !![1,-3;0,31] (cmRadical/10)))
    {ι : Type} {l : Filter ι} [l.NeBot] {m : Filter ℂ} (τ : ι → ℂ)
    (j₀ : ι) (hj₀ : τ j₀ = cmRadical/10)
    (hz : Tendsto (fun j => Periodic.qParam 1 (τ j / 31)) l (𝓝 0))
    (hτ : Tendsto τ l m)
    (hτ' : ∀ i, Tendsto (fun j => fracAct (hecke 31 i) (τ j)) l m)
    (hne : ∀ j, Θ (τ j) ≠ 0)
    (hΘ : (Θ, PowerSeries.map (Int.castRingHom ℂ) B) ∈ ParamGerm.ring m (Periodic.qParam 1))
    (ht : (t, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈
      ParamGerm.ring m (Periodic.qParam 1))
    (hn : (N, PowerSeries.map (Int.castRingHom ℂ)
      (B^(p-1) * inertFranelValue (3*(p-1)/4+1) (PowerSeries.X*u))) ∈
      ParamGerm.ring m (Periodic.qParam 1))
    (P : Polynomial (Polynomial ℂ))
    (h : ∀ j, (∏ i, (C ((31 : ℂ)^(p-1))*X -
        C ((31 : ℂ)^(p-1)*(slashEven (p-1) N (hecke 31 i) (τ j) / Θ (τ j)^(p-1))))) =
      P.map (eval₂RingHom (RingHom.id ℂ) (t (τ j)))) :
    InertHeckeInput p := by
  obtain ⟨W,hW⟩ := inertN_congr p (by omega) B (PowerSeries.X*u) hb (by simp) hF
  obtain ⟨v,hv⟩ := inverse_cusp_unit B hb
  let z := fun j => Periodic.qParam 1 (τ j / 31)
  let e := PowerSeries.map (Int.castRingHom ℂ)
  let U := inertAt31 (e (1 + PowerSeries.X*v))
  let a : ParamGerm.ring l z := ⟨_,inert_base_mem hz hτ Θ _ hΘ⟩
  let T : ParamGerm.ring l z := ⟨_,inert_base_mem hz hτ t _ ht⟩
  have hU : inertAt31 (e B) * U = 1 := by
    unfold U
    rw [← map_mul, ← map_mul, hv, map_one, map_one]
  let b : ParamGerm.ring l z := ⟨_,inverse_regular a hne U hU⟩
  let n : Option (ZMod 31) → ParamGerm.ring l z :=
    fun i => ⟨_,inert_branch_mem hz i (hτ' i) N _ hn⟩
  let r : Option (ZMod 31) → ParamGerm.ring l z := fun i =>
    (if i = none then (31 : ParamGerm.ring l z)^(2*(p-1)) else 1) * n i * b^(p-1)
  have hr (i : Option (ZMod 31)) (j : ι) :
      ParamGerm.eval l z j (r i) = (31 : ℂ)^(p-1) *
        (slashEven (p-1) N (hecke 31 i) (τ j) / Θ (τ j) ^ (p-1)) := by
    unfold r
    simp only [map_mul, map_pow, apply_ite (ParamGerm.eval l z j), map_ofNat, map_one]
    exact inert_slash_formula (p-1) N i (τ j) (Θ (τ j))
  have hcm : Θ (cmRadical/10) ≠ 0 := hj₀ ▸ hne j₀
  refine inert50_from_analytic_roots hp hj _ inertQ_root31 B W u hu hb hW Θ t N hcm htcm
    hN hlaw (constants l z) T r (expansion l z) (ParamGerm.eval l z j₀)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ P ?_
  · rw [← PowerSeries.map_X (Int.castRingHom ℂ), ← map_mul]
    rfl
  · exact congrArg t hj₀
  · intro i
    unfold r
    simp only [map_mul (expansion l z), map_pow (expansion l z),
      apply_ite (expansion l z), map_ofNat (expansion l z), map_one (expansion l z)]
    rw [mul_assoc, ← mul_pow, mul_comm (expansion l z b)]
    change _ * (inertAt31 (e B) * U)^(p-1) = _
    rw [hU, one_pow, mul_one]
    rfl
  · intro i
    rw [hr, hj₀]
  · apply ParamGerm.poly_ext hz (fun j => Complex.exp_ne_zero _)
    intro j
    have he : (ParamGerm.eval l z j).comp (eval₂RingHom (constants l z) T) =
        eval₂RingHom (RingHom.id ℂ) (t (τ j)) := by
      ext <;> simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, eval₂_C] <;> rfl
    rw [Polynomial.map_map, he]
    rw [Polynomial.map_prod, ← h j]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, map_pow, map_ofNat, hr]

end Q494.Modular



