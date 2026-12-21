import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace FujiiPaper
namespace FiniteReversal

noncomputable section

/-- Taylor polynomial of exp(-z), including the term of degree m. -/
def taylor (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => taylor z m + (-z)^(m+1) / (m+1).factorial

/-- Primitive with zero constant term of x^j times the Taylor approximation
to exp(-x^5/5). -/
def primitive (j : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x^(j+1) / (j+1 : ℕ)
  | m+1 => primitive j x m + (-1:ℝ)^(m+1) * x^(5*(m+1)+j+1) /
      (5^(m+1) * ((m+1).factorial : ℝ) * ((5*(m+1)+j+1 : ℕ) : ℝ))

theorem primitive_derivative (j m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => primitive j y m) (x^j * taylor (x^5/5) m) x := by
  induction m with
  | zero =>
    convert (hasDerivAt_pow (j+1) x).div_const ((j+1 : ℕ) : ℝ) using 1
    simp [taylor, Nat.cast_add_one, ne_of_gt (show 0 < (j:ℝ)+1 by positivity)]
  | succ m ih =>
    let d : ℝ := 5^(m+1) * ((m+1).factorial : ℝ) * ((5*(m+1)+j+1 : ℕ) : ℝ)
    convert ih.add (((hasDerivAt_pow (5*(m+1)+j+1) x).const_mul ((-1:ℝ)^(m+1))).div_const d) using 1
    rw [taylor, show -(x^5/5) = (-1:ℝ)*x^5/5 by ring, div_pow, mul_pow, ← pow_mul]
    simp only [d, Nat.add_sub_cancel, pow_add]
    field_simp
    <;> ring

theorem taylor_bounds_at_three_primes :
    (0.197:ℝ) < (5/4:ℝ)^2 * taylor ((5/4:ℝ)^5/5) 5 -
      (3/4:ℝ)^2 * taylor ((3/4:ℝ)^5/5) 2 -
      (7/4:ℝ)^2 * taylor ((7/4:ℝ)^5/5) 14 ∧
    taylor ((7/4:ℝ)^5/5) 14 < 0.038 := by
  norm_num [taylor, Nat.factorial]

private theorem tilted_taylor_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp y * taylor y m)
      (Real.exp x * (-x)^m / m.factorial) x := by
  induction m with
  | zero => simpa [taylor] using Real.hasDerivAt_exp x
  | succ m ih =>
    have h := ih.add (((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_id x).neg.pow (m+1)).div_const ((m+1).factorial : ℝ))))
    convert h using 1
    · funext y
      simp [taylor, mul_add]
    · simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, Pi.pow_apply, Pi.neg_apply, neg_one_mul]
      field_simp
      <;> ring

private theorem taylor_zero (m : ℕ) : taylor 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [taylor, ih]

theorem exp_le_even_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ taylor x (2*n) := by
  have hm : Monotone (fun y => Real.exp y * taylor y (2*n)) :=
    monotone_of_deriv_nonneg (fun y => (tilted_taylor_deriv _ y).differentiableAt) (fun y => by
      rw [(tilted_taylor_deriv _ y).deriv, pow_mul]
      positivity)
  have h := hm hx
  simp only [taylor_zero, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x), mul_comm]
  exact h

theorem odd_taylor_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    taylor x (2*n+1) ≤ Real.exp (-x) := by
  have hm : AntitoneOn (fun y => Real.exp y * taylor y (2*n+1)) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) (fun y _ =>
      (tilted_taylor_deriv _ y).continuousAt.continuousWithinAt)
      (fun y _ => (tilted_taylor_deriv _ y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : 0 ≤ y := interior_subset hy
        rw [(tilted_taylor_deriv _ y).deriv, pow_succ, pow_mul]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hy'))
  have h := hm (Set.left_mem_Ici) hx hx
  simp only [taylor_zero, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos x), mul_comm]
  exact h

def comparisonWeight (t : ℝ) := t^2 * Real.exp (-(t^5/5))

theorem comparisonWeight_three_primes :
    0.197 < comparisonWeight (5/4) - comparisonWeight (3/4) - comparisonWeight (7/4) := by
  have h₅ := odd_taylor_le_exp 2 (x := (5/4:ℝ)^5/5) (by positivity)
  have h₃ := exp_le_even_taylor 1 (x := (3/4:ℝ)^5/5) (by positivity)
  have h₇ := exp_le_even_taylor 7 (x := (7/4:ℝ)^5/5) (by positivity)
  unfold comparisonWeight
  linarith [taylor_bounds_at_three_primes.1]

theorem primitive_endpoint_bounds :
    primitive 1 (7/4) 10 - primitive 1 (3/4) 10 + 0.038/(7/4:ℝ)^3 < 0.569 ∧
    primitive 2 (7/4) 10 - primitive 2 (3/4) 10 + 0.038/(7/4:ℝ)^2 < 0.647 ∧
    0.17 < primitive 1 (7/4) 9 - primitive 1 (5/4) 9 := by
  norm_num [primitive, Nat.factorial]

/-- Geometric majorant for the kernel tail in the finite-scale reversal.
The hypotheses on the remainder are precisely its positivity and the
pointwise bound needed beyond the first three odd primes. -/
theorem reversal_integer_tail (R : ℝ → ℝ)
    (hR : ∀ t ≥ (11/4:ℝ), 0 ≤ R t ∧ R t ≤ (7/32) / t^3 * Real.exp (-(t^5/5))) :
    Summable (fun k : ℕ => comparisonWeight ((k+11:ℝ)/4) + R ((k+11:ℝ)/4)) ∧
    (∑' k : ℕ, (comparisonWeight ((k+11:ℝ)/4) + R ((k+11:ℝ)/4))) < 0.00001 := by
  have expBound : Real.exp (-2) ≤ 1/6 := by
    apply (exp_le_even_taylor 3 (x := 2) (by norm_num)).trans
    norm_num [taylor, Nat.factorial]
  have sqBound (k : ℕ) : (k+11:ℝ)^2 ≤ (2:ℝ)^(k+11) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k+1+11 = (k+11)+1 by omega, pow_succ (2:ℝ) (k+11)]
      push_cast
      nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  let C : ℝ := (1/3:ℝ)^11 / 8
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (1:ℝ)/3 < 1)).mul_left C
  have bound (k : ℕ) : comparisonWeight ((k+11:ℝ)/4) + R ((k+11:ℝ)/4) ≤ C*(1/3)^k := by
    let t : ℝ := (k+11:ℝ)/4
    have ht : 11/4 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have htpos : 0 < t := by linarith
    have h4 : (11/4:ℝ)^4 ≤ t^4 := by gcongr
    have h5 : 8*t ≤ t^5/5 := by nlinarith [mul_nonneg (show 0 ≤ t^4-40 by linarith) htpos.le]
    have hr : (7/32)/t^3 ≤ t^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have he : Real.exp (-(t^5/5)) ≤ (1/6:ℝ)^(k+11) := calc
      _ ≤ Real.exp (↑(k+11:ℕ)*(-2:ℝ)) := by apply Real.exp_le_exp.mpr; dsimp [t] at h5 ⊢; push_cast; linarith
      _ = _ := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr
    change t^2 * _ + R t ≤ _
    calc
      _ ≤ 2*t^2 * Real.exp (-(t^5/5)) := by
        nlinarith [(hR t ht).2, mul_le_mul_of_nonneg_right hr (Real.exp_pos (-(t^5/5))).le]
      _ ≤ 2*t^2 * (1/6:ℝ)^(k+11) := by gcongr
      _ ≤ ((2:ℝ)^(k+11) * (1/6)^(k+11))/8 := by
        dsimp [t]; nlinarith [mul_le_mul_of_nonneg_right (sqBound k) (show 0 ≤ (1/6:ℝ)^(k+11) by positivity)]
      _ = _ := by rw [← mul_pow, show (2:ℝ)*(1/6) = 1/3 by norm_num, pow_add]; unfold C; ring
  have hs := Summable.of_nonneg_of_le (fun k : ℕ => add_nonneg
    (show 0 ≤ comparisonWeight ((k+11:ℝ)/4) by unfold comparisonWeight; positivity)
    (hR _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).1) bound geo.summable
  refine ⟨hs, (hs.tsum_le_tsum bound geo.summable).trans_lt ?_⟩
  rw [geo.tsum_eq]
  norm_num [C]

end
end FiniteReversal
end FujiiPaper
