import Q494.InertClear
import Q494.T1InertGermFilter
import Q494.T1InertGermBranch

namespace Q494.Modular
open UpperHalfPlane Filter Topology Function Polynomial
set_option maxHeartbeats 1200000

private theorem inert_linear_limit {ι : Type} [DecidableEq ι]
    (a : ℂ) (b : ι → ℍ → ℂ) (c : ι → ℂ)
    (hb : ∀ i, Tendsto (b i) atImInfty (𝓝 (c i))) (s : Finset ι) (d : ℕ) :
    Tendsto (fun z : ℍ => (∏ i ∈ s, (C a * X - C (b i z))).coeff d)
      atImInfty (𝓝 ((∏ i ∈ s, (C a * X - C (c i))).coeff d)) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, coeff_mul]
    apply tendsto_finset_sum
    intro j _
    refine Tendsto.mul ?_ (ih j.2)
    simp only [coeff_sub, coeff_C]
    by_cases h : j.1 = 0
    · simp only [h, if_true]
      exact tendsto_const_nhds.sub (hb i)
    · simp only [if_neg h]
      exact tendsto_const_nhds

theorem inertClear_cusp (k : ℕ) (N D : ℂ → ℂ) (d : ℕ) (hd : d ≤ 32)
    {a b c : ℂ} (hn : Tendsto N (comap Complex.im atTop) (𝓝 a))
    (hx : Tendsto (fun z : ℍ => Periodic.qParam 1 z * Eta.actualX z)
      atImInfty (𝓝 b))
    (hD : Tendsto (fun z : ℍ => Periodic.qParam 1 z * D z)
      atImInfty (𝓝 c)) :
    ∃ w : ℂ, Tendsto (fun z : ℍ => Periodic.qParam 1 z ^ (k*32) *
      inertClear k N D d z) atImInfty (𝓝 w) := by
  classical
  let r := fun i : Option (ZMod 31) => if i = none then (31 : ℂ)^(2*k) else 1
  have hbranch (i : Option (ZMod 31)) :
      Tendsto (fun z : ℍ => (31 : ℂ)^k * slashEven k N (hecke 31 i) z)
        atImInfty (𝓝 (r i * a)) := by
    have h := (hn.comp (inert_cusp_tendsto i)).comp tendsto_coe_atImInfty
    apply (tendsto_const_nhds.mul h).congr'
    filter_upwards with z
    simpa only [r, Function.comp_apply, inv_one, one_pow, mul_one, div_one] using
      inert_slash_formula k N i z 1
  have hs := inert_linear_limit ((31 : ℂ)^k)
    (fun i (z : ℍ) => (31 : ℂ)^k * slashEven k N (hecke 31 i) z)
    (fun i => r i * a) hbranch Finset.univ d
  refine ⟨_, ((hs.mul (hx.pow (k*d))).mul (hD.pow (k*(32-d)))).congr' ?_⟩
  filter_upwards with z
  change inertSym k N d z * (_ * _) ^ (k*d) * (_ * _) ^ (k*(32-d)) = _
  unfold inertClear
  rw [mul_pow, mul_pow, show k*32 = k*d + k*(32-d) by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd], pow_add]
  ring

end Q494.Modular
