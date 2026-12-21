import Mathlib

namespace Q494.Modular

noncomputable section

abbrev IntMat := Matrix (Fin 2) (Fin 2) ℤ

def rowValue (M : IntMat) (i : Fin 2) (z : ℂ) : ℂ :=
  (M i 0 : ℂ) * z + M i 1

def fracAct (M : IntMat) (z : ℂ) : ℂ :=
  rowValue M 0 z / rowValue M 1 z

def slashTwo (H : ℂ → ℂ) (M : IntMat) (z : ℂ) : ℂ :=
  (M.det : ℂ) / rowValue M 1 z ^ 2 * H (fracAct M z)

def traceRoot (p : ℂ) (H : ℂ → ℂ) (R : IntMat) (z : ℂ) : ℂ :=
  p * H z / slashTwo H R z

theorem rowValue_mul (M N : IntMat) (i : Fin 2) (z : ℂ)
    (hn : rowValue N 1 z ≠ 0) :
    rowValue (M * N) i z = rowValue M i (fracAct N z) * rowValue N 1 z := by
  unfold fracAct
  rw [show rowValue M i (rowValue N 0 z / rowValue N 1 z) =
    (M i 0 : ℂ) * (rowValue N 0 z / rowValue N 1 z) + M i 1 from rfl,
    add_mul, mul_assoc, div_mul_cancel₀ _ hn]
  simp only [rowValue, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

theorem fracAct_mul (M N : IntMat) (z : ℂ) (hn : rowValue N 1 z ≠ 0) :
    fracAct (M * N) z = fracAct M (fracAct N z) := by
  rw [fracAct, rowValue_mul M N 0 z hn, rowValue_mul M N 1 z hn,
    mul_div_mul_right _ _ hn] <;> rfl

theorem slashTwo_mul (H : ℂ → ℂ) (M N : IntMat) (z : ℂ)
    (hn : rowValue N 1 z ≠ 0) :
    slashTwo H (M * N) z = slashTwo (slashTwo H M) N z := by
  unfold slashTwo
  rw [fracAct_mul M N z hn, rowValue_mul M N 1 z hn, Matrix.det_mul,
    Int.cast_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring

theorem slashTwo_sign (H : ℂ → ℂ) (W R : IntMat) (z s : ℂ)
    (hr : rowValue R 1 z ≠ 0)
    (hs : slashTwo H W (fracAct R z) = s * H (fracAct R z)) :
    slashTwo H (W * R) z = s * slashTwo H R z := by
  rw [slashTwo_mul H W R z hr]
  change (R.det : ℂ) / rowValue R 1 z ^ 2 * slashTwo H W (fracAct R z) =
    s * ((R.det : ℂ) / rowValue R 1 z ^ 2 * H (fracAct R z))
  rw [hs]
  ring

theorem traceRoot_transform (p : ℂ) (H : ℂ → ℂ) (M R W S : IntMat) (z s : ℂ)
    (hm : rowValue M 1 z ≠ 0) (hd : M.det ≠ 0)
    (hr : rowValue S 1 z ≠ 0) (hs : s ≠ 0)
    (hf : R * M = W * S)
    (ha : slashTwo H M z = s * H z)
    (hb : slashTwo H W (fracAct S z) = s * H (fracAct S z)) :
    traceRoot p H R (fracAct M z) = traceRoot p H S z := by
  have h := slashTwo_sign H W S z s hr hb
  rw [← hf, slashTwo_mul H R M z hm] at h
  have hdet : (M.det : ℂ) ≠ 0 := by exact_mod_cast hd
  have hc : (M.det : ℂ) / rowValue M 1 z ^ 2 ≠ 0 :=
    div_ne_zero hdet (pow_ne_zero _ hm)
  unfold traceRoot
  change (M.det : ℂ) / rowValue M 1 z ^ 2 * H (fracAct M z) = s * H z at ha
  change (M.det : ℂ) / rowValue M 1 z ^ 2 * slashTwo H R (fracAct M z) =
    s * slashTwo H S z at h
  rw [← mul_div_mul_left (p * H (fracAct M z)) (slashTwo H R (fracAct M z)) hc,
    mul_left_comm _ p,
    ha, h, mul_left_comm p s, mul_div_mul_left _ _ hs]

theorem trace_permutation {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (p : ℂ) (H : ℂ → ℂ) (R : ι → IntMat) (M : IntMat) (z : ℂ)
    (h : ∀ i, traceRoot p H (R i) (fracAct M z) = traceRoot p H (R (σ i)) z) :
    (∑ i, traceRoot p H (R i) (fracAct M z)) = ∑ i, traceRoot p H (R i) z := by
  simp_rw [h]
  exact Equiv.sum_comp σ (fun i => traceRoot p H (R i) z)

theorem traceRoot_fixed (p g : ℂ) (H : ℂ → ℂ) (M W R : IntMat) (z s : ℂ)
    (hf : M = W * R) (hr : rowValue R 1 z ≠ 0)
    (ha : slashTwo H W (fracAct R z) = s * H (fracAct R z))
    (hs : s ^ 2 = 1) (hfix : fracAct M z = z) (hd : (M.det : ℂ) = g * p)
    (hz : rowValue M 1 z ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0) (hh : H z ≠ 0) :
    traceRoot p H R z = s * rowValue M 1 z ^ 2 / g := by
  have h := slashTwo_sign H W R z s hr ha
  rw [← hf] at h
  change (M.det : ℂ) / rowValue M 1 z ^ 2 * H (fracAct M z) = s * slashTwo H R z at h
  rw [hfix, hd] at h
  have hn : s ≠ 0 := by
    intro e
    simp [e] at hs
  have he : slashTwo H R z = (g * p / rowValue M 1 z ^ 2 * H z) / s :=
    (eq_div_iff hn).mpr (by rw [mul_comm, ← h])
  unfold traceRoot
  rw [he]
  field_simp
  <;> ring

def slashEven (k : ℕ) (H : ℂ → ℂ) (M : IntMat) (z : ℂ) : ℂ :=
  (M.det : ℂ) ^ k / rowValue M 1 z ^ (2 * k) * H (fracAct M z)

theorem slashEven_mul (k : ℕ) (H : ℂ → ℂ) (M N : IntMat) (z : ℂ)
    (hn : rowValue N 1 z ≠ 0) :
    slashEven k H (M * N) z = slashEven k (slashEven k H M) N z := by
  unfold slashEven
  rw [fracAct_mul M N z hn, rowValue_mul M N 1 z hn, Matrix.det_mul, Int.cast_mul,
    mul_pow, mul_pow, div_eq_mul_inv, mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring

theorem inert_fixed_factor (k : ℕ) (N : ℂ → ℂ) (z θ a : ℂ)
    (hz : z ^ 2 = -3 / 10) (ht : θ ≠ 0) (hv : N z = θ ^ k * a)
    (hinv : slashEven k N !![1,0;10,1] (fracAct !![1,-3;0,31] z) =
      N (fracAct !![1,-3;0,31] z)) :
    slashEven k N !![1,-3;0,31] z / θ ^ k =
      31 ^ k / (1 + 10 * z) ^ (2 * k) * a := by
  have hden : 10 * z + 1 ≠ 0 := by
    intro h
    have he : z = -1 / 10 := by linear_combination h / 10
    rw [he] at hz
    norm_num at hz
  have hfix : fracAct !![1,-3;10,1] z = z := by
    norm_num [fracAct, rowValue]
    apply (div_eq_iff hden).mpr
    linear_combination -10 * hz
  have hf : (!![1,0;10,1] : IntMat) * !![1,-3;0,31] = !![1,-3;10,1] := by decide
  have hr : rowValue !![1,-3;0,31] 1 z ≠ 0 := by norm_num [rowValue]
  have h := slashEven_mul k N !![1,0;10,1] !![1,-3;0,31] z hr
  rw [hf] at h
  have he : slashEven k N !![1,-3;10,1] z = slashEven k N !![1,-3;0,31] z := by
    rw [h]
    exact congrArg (fun v : ℂ => ((!![1,-3;0,31] : IntMat).det : ℂ) ^ k /
      rowValue !![1,-3;0,31] 1 z ^ (2 * k) * v) hinv
  rw [← he]
  unfold slashEven
  rw [hfix, hv, show (!![1,-3;10,1] : IntMat).det = 31 by decide]
  norm_num [rowValue]
  rw [add_comm (10 * z) 1, mul_left_comm _ (θ ^ k)]
  exact mul_div_cancel_left₀ _ (pow_ne_zero k ht)

end
end Q494.Modular
