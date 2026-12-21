import Q494.T1InertGermBranch
import Q494.T1InertGermPoly
import Q494.T1InertGermN
import Q494.T1InertN

namespace Q494.Modular
open Filter Topology Function Q494.ParamGerm Polynomial
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000

theorem inert_from_germs {p : ℕ} [Fact p.Prime]
    (hp : 7 < p) (hj : jacobiSym (-30) p = -1)
    (B u : PowerSeries ℤ)
    (hu : PowerSeries.constantCoeff u = 1) (hb : PowerSeries.constantCoeff B = 1)
    (hF : B = PowerSeries.subst (PowerSeries.X*u) (PowerSeries.mk franelFourth))
    (Θ t N : ℂ → ℂ) (htcm : t (cmRadical/10) = (36 : ℂ)⁻¹)
    (hN : ∀ z, N z = Θ z ^ (p-1) * inertFranelValue (3*(p-1)/4+1) (t z))
    (hlaw : ∀ M : IntMat, InW10 1 M →
      let w := fracAct !![1,-3;0,31] (cmRadical/10)
      slashTwo Θ M w = Θ w ∧ t (fracAct M w) = t w)
    {ι : Type} {l : Filter ι} [l.NeBot] {m : Filter ℂ} (τ : ι → ℂ)
    (j₀ : ι) (hj₀ : τ j₀ = cmRadical/10)
    (hz : Tendsto (fun j => Periodic.qParam 1 (τ j / 31)) l (𝓝 0))
    (hτ : Tendsto τ l m)
    (hτ' : ∀ i, Tendsto (fun j => fracAct (hecke 31 i) (τ j)) l m)
    (hne : ∀ j, Θ (τ j) ≠ 0)
    (hΘ : (Θ, PowerSeries.map (Int.castRingHom ℂ) B) ∈ ParamGerm.ring m (Periodic.qParam 1))
    (ht : (t, PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X*u)) ∈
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
  have hn := inert_N_mem p B u Θ t N hΘ ht hN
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
  refine inert_from_analytic_roots hp hj _ inertQ_root31 B W u hu hb hW Θ t N hcm htcm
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


