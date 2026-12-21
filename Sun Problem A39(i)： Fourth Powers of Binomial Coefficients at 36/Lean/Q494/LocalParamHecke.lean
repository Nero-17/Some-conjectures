import Q494.LocalParamPole
import Q494.ModularHeckeFinal

noncomputable section
namespace Q494.Modular
open Polynomial Filter Topology Q494.ParamGerm
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000
variable {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}

theorem hecke_functions_of_regular {p : ℕ} [Fact p.Prime]
    (h : Tendsto z l (𝓝 0)) (hn : ∀ i, z i ≠ 0)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ) (ζ : ℂ)
    (r u v t : PowerSeries ℤ) (A : ℕ → ℂ)
    (f : ι → ℂ) (g : Option (ZMod p) → ι → ℂ)
    (ht : (f, traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∈ ParamGerm.ring l z)
    (hinf : ((fun j => z j ^ (p*(p-1)) * g none j),
      traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∈ ParamGerm.ring l z)
    (hfin : ∀ i : ZMod p, (g (some i),
      traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val) ∈ ParamGerm.ring l z)
    (htr : ∀ j, f j^(p-1)*(∑ i, g i j) = ∑ n ∈ Finset.range p, A n*(f j)^n)
    (hlow : ∀ j < p, ∀ k, f k^(p-1)*(∏ i, (X - C (g i k))).coeff j =
      ∑ i ∈ Finset.range (N j), a j i * (f k)^i) :
    ∃ (T : D h) (roots : Option (ZMod p) → D h),
      F h T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)) ∧
      G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
        F h (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)) ∧
      (∀ i, F h (roots (some i)) =
        G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
          regularRotation p ζ r i.val)) ∧
      T^(p-1)*(∑ i, roots i) = ∑ n ∈ Finset.range p, scalar h (A n)*T^n ∧
      (∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
        ∑ i ∈ Finset.range (N j), scalar h (a j i) * T^i) ∧
      (∀ j, ev h hn j T = f j) ∧ (∀ i j, ev h hn j (roots i) = g i j) := by
  obtain ⟨T,hT,heT⟩ := holomorphic h hn _ _ ht
  obtain ⟨b,hb,heb⟩ := pole h hn (p*(p-1)) (g none) _ hinf
  choose w hw hew using fun i => holomorphic h hn _ _ (hfin i)
  let roots : Option (ZMod p) → D h := fun i => Option.elim i b w
  have hr (i : Option (ZMod p)) (j : ι) : ev h hn j (roots i) = g i j := by
    cases i with
    | none => exact hb j
    | some i => exact hw i j
  refine ⟨T,roots,heT,?_,hew,?_,?_,hT,hr⟩
  · rw [map_pow (traceAtPowerHom _), traceAtPowerHom_X, ← pow_mul]
    exact heb
  · apply ext_ev h hn
    intro j
    simp only [map_mul, map_sum, map_pow, ev_scalar, hT, hr]
    exact htr j
  · intro j hj
    apply ext_ev h hn
    intro k
    rw [map_mul, map_pow, product_coeff_map]
    simp only [map_sum, map_mul, map_pow, ev_scalar, hT, hr]
    exact hlow j hj k

end Q494.Modular
