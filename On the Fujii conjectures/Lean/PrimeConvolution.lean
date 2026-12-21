import IntegerSlice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory
open scoped Topology
namespace FujiiPaper
noncomputable section

private def classSum (kernel : MellinFamily) (k r : ℕ) (X : ℝ) : ℝ :=
  ∑' p : {p : ℕ // p.Prime ∧ p % 4 = r}, kernel.K 1 k ((p.val : ℝ)/X)

/-- Tonelli on a single residue class. The positive Mellin identity itself
implies integrability of each prime term. -/
private theorem class_convolution (kernel : MellinFamily) {k r : ℕ} (hk : 1 ≤ k)
    (p₀ : {p : ℕ // p.Prime ∧ p % 4 = r}) {X : ℝ} (hX : 0 < X)
    (hs : Summable (fun p : {p : ℕ // p.Prime ∧ p % 4 = r} =>
      kernel.K 1 (k+1 : ℕ) ((p.val : ℝ)/X)))
    (hK : ∀ p : {p : ℕ // p.Prime ∧ p % 4 = r},
      kernel.K 1 (k+1 : ℕ) ((p.val : ℝ)/X) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t/X)) * kernel.K 1 k ((p.val : ℝ)/t) / t) :
    IntegrableOn (fun t => Real.exp (-(t/X)) * classSum kernel k r t / t) (Ioi 0) ∧
    classSum kernel (k+1) r X = laplaceStep (classSum kernel k r) X := by
  let term (p : {p : ℕ // p.Prime ∧ p % 4 = r}) (t : ℝ) :=
    Real.exp (-(t/X)) * kernel.K 1 k ((p.val : ℝ)/t) / t
  have hpos (p : {p : ℕ // p.Prime ∧ p % 4 = r}) :
      0 < kernel.K 1 (k+1 : ℕ) ((p.val : ℝ)/X) :=
    kernel.positive _ _ _ zero_lt_one (by positivity)
      (div_pos (by exact_mod_cast p.property.1.pos) hX)
  have hi (p) : IntegrableOn (term p) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    exact (hK p ▸ hpos p).ne'
  have hnorm (p) : (∫ t in Ioi (0:ℝ), ‖term p t‖) = kernel.K 1 (k+1 : ℕ) ((p.val : ℝ)/X) := by
    rw [hK p]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hkp := kernel.positive 1 (k : ℝ) ((p.val : ℝ)/t) zero_lt_one
      (by exact_mod_cast (by omega : 0 < k)) (div_pos (by exact_mod_cast p.property.1.pos) ht')
    exact Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hkp.le) ht'.le)
  have swap := integral_tsum_of_summable_integral_norm hi (hs.congr (fun p => (hnorm p).symm))
  have hsum (t : ℝ) : (∑' p, term p t) = Real.exp (-(t/X)) * classSum kernel k r t / t := by
    simp only [term, classSum, div_eq_mul_inv, tsum_mul_right, tsum_mul_left]
  have hresult : classSum kernel (k+1) r X = laplaceStep (classSum kernel k r) X := by
    unfold classSum laplaceStep
    simpa only [← hK, hsum, classSum, term] using swap
  refine ⟨?_, hresult⟩
  apply Integrable.of_integral_ne_zero
  change laplaceStep (classSum kernel k r) X ≠ 0
  rw [← hresult]
  exact (lt_of_lt_of_le (hpos p₀) (hs.le_tsum p₀ fun p _ => (hpos p).le)).ne'

/-- The signed prime-sum recurrence and absolute convergence follow from
the individual kernel identities and summability on each residue class. -/
theorem race_convolution (kernel : MellinFamily)
    (hs : ∀ k : ℕ, 1 ≤ k → ∀ X > 0, ∀ r : ℕ,
      Summable (fun p : {p : ℕ // p.Prime ∧ p % 4 = r} => kernel.K 1 (k+1 : ℕ) ((p.val : ℝ)/X)))
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ X > 0, ∀ p : ℕ, p.Prime →
      kernel.K 1 (k+1 : ℕ) ((p : ℝ)/X) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t/X)) * kernel.K 1 k ((p : ℝ)/t) / t) :
    (∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      IntegrableOn (fun t => Real.exp (-(t/X)) * (-race kernel 1 k t) / t) (Ioi 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, 0 < X →
      -race kernel 1 (k+1 : ℕ) X = laplaceStep (fun t => -race kernel 1 k t) X) := by
  have both (k : ℕ) (hk : 1 ≤ k) (X : ℝ) (hX : 0 < X) (r : ℕ)
      (p₀ : {p : ℕ // p.Prime ∧ p % 4 = r}) :=
    class_convolution kernel hk p₀ hX (hs k hk X hX r) (fun p => hK k hk X hX p.val p.property.1)
  have form (k : ℕ) (X t : ℝ) :
      Real.exp (-(t/X)) * (-race kernel 1 k t) / t =
      Real.exp (-(t/X)) * classSum kernel k 3 t / t -
      Real.exp (-(t/X)) * classSum kernel k 1 t / t := by
    unfold race classSum
    ring
  constructor
  · intro k hk X hX
    simp_rw [form]
    exact (both k hk X hX 3 ⟨3, by decide⟩).1.sub (both k hk X hX 1 ⟨5, by decide⟩).1
  · intro k hk X hX
    obtain ⟨hi₃, he₃⟩ := both k hk X hX 3 ⟨3, by decide⟩
    obtain ⟨hi₁, he₁⟩ := both k hk X hX 1 ⟨5, by decide⟩
    change -(classSum kernel (k+1) 1 X - classSum kernel (k+1) 3 X) = _
    rw [neg_sub, he₃, he₁]
    simp only [laplaceStep, form, integral_sub hi₃ hi₁]

end
end FujiiPaper
