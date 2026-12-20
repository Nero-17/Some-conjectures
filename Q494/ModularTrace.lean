import Q494.ModularLevel
import Q494.ModularReduction

namespace Q494.Modular

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem trace_infinity (H : ℂ → ℂ) (z : ℂ) :
    traceRoot p H (hecke p none) z = H z / H (p * z) := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp [traceRoot, slashTwo, fracAct, rowValue, hecke, Matrix.det_fin_two,
    mul_div_mul_left _ _ hn]

theorem trace_finite (H : ℂ → ℂ) (z : ℂ) (j : ZMod p) :
    traceRoot p H (hecke p (some j)) z =
      (p : ℂ)^2 * (H z / H ((z + j.val) / p)) := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp [traceRoot, slashTwo, fracAct, rowValue, hecke, Matrix.det_fin_two]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp <;> ring

theorem trace_cusp (H : ℂ → ℂ) (z : ℂ) :
    (∑ i, traceRoot p H (hecke p i) z) =
      H z / H (p * z) + (p : ℂ)^2 * H z *
        ∑ j : ZMod p, (H ((z + j.val) / p))⁻¹ := by
  rw [Fintype.sum_option, trace_infinity]
  simp_rw [trace_finite, div_eq_mul_inv, ← mul_assoc]
  rw [Finset.mul_sum]

theorem product_invariant (hn : ¬ (p : ℤ) ∣ 10)
    {g : ℤ} (hg : g ∣ 10) (hg0 : g ≠ 0) {M : IntMat} (hm : InW10 g M)
    (H : ℂ → ℂ) (z s : ℂ) (hs : s ≠ 0) (hz : rowValue M 1 z ≠ 0)
    (ha : slashTwo H M z = s * H z)
    (hb : ∀ W, InW10 g W → ∀ i, slashTwo H W (fracAct (hecke p i) z) =
      s * H (fracAct (hecke p i) z)) :
    (∏ i, (X - C (traceRoot p H (hecke p i) (fracAct M z)))) =
      ∏ i, (X - C (traceRoot p H (hecke p i) z)) := by
  obtain ⟨σ,hσ⟩ := hecke_permutation (p := p) hn hg hm
  have e (i : Option (ZMod p)) : traceRoot p H (hecke p i) (fracAct M z) =
      traceRoot p H (hecke p (σ i)) z := by
    obtain ⟨W,hw,eq⟩ := hσ i
    exact traceRoot_transform p H M _ W _ z s hz (by rw [hm.1]; exact hg0)
      (hecke_row_ne _ z) hs eq ha (hb W hw _)
  simp_rw [e]
  exact Equiv.prod_comp σ (fun i => X - C (traceRoot p H (hecke p i) z))

end Q494.Modular
