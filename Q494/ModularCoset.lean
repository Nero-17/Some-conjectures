import Mathlib

namespace Q494.Modular

variable {K : Type*} [Field K] [CharZero K]

def wTwo (h : K) := -4 * (h + 5) / (h + 4)
def wTen (h : K) := 20 / h
def cuspU (h : K) := h * (h + 5) / (h + 4)
def cuspX (u : K) := u + 6 + 25 / u

theorem wTwo_action (h : K) (h4 : h + 4 ≠ 0) :
    wTwo (wTwo h) = h ∧ cuspU (wTwo h) = cuspU h := by
  have hn : wTwo h + 4 ≠ 0 := by
    have he : wTwo h + 4 = -4 / (h + 4) := by
      unfold wTwo
      field_simp
      <;> ring
    rw [he]
    exact div_ne_zero (by norm_num) h4
  constructor
  · change -4 * (wTwo h + 5) / (wTwo h + 4) = h
    apply (div_eq_iff hn).2
    unfold wTwo
    field_simp
    <;> ring
  · unfold cuspU
    apply (div_eq_iff hn).2
    unfold wTwo
    field_simp
    <;> ring

theorem wTen_action (h : K) (h0 : h ≠ 0) (h4 : h + 4 ≠ 0)
    (h5 : h + 5 ≠ 0) :
    wTen (wTen h) = h ∧ cuspU (wTen h) = 25 / cuspU h := by
  have hn : wTen h + 4 ≠ 0 := by
    have he : wTen h + 4 = 4 * (h + 5) / h := by
      unfold wTen
      field_simp
      <;> ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) h5) h0
  constructor
  · unfold wTen
    field_simp
  · unfold cuspU
    apply (div_eq_iff hn).2
    unfold wTen
    field_simp
    <;> ring

theorem cuspX_inversion (u : K) (hu : u ≠ 0) :
    cuspX (25 / u) = cuspX u := by
  unfold cuspX
  field_simp
  <;> ring

theorem cusp_elliptic_values (i : K) (hi : i ^ 2 = -1) :
    wTwo (-4 + 2 * i) = -4 + 2 * i ∧
    cuspU (-4 + 2 * i) = -3 + 4 * i ∧ cuspX (-3 + 4 * i) = 0 := by
  have hn : -4 + 2 * i + 4 ≠ 0 := by
    intro he
    have hzero : i = 0 := by linear_combination he / 2
    rw [hzero] at hi
    norm_num at hi
  have hu : -3 + 4 * i ≠ 0 := by
    intro he
    have hzero : (25 : K) = 0 := by
      linear_combination 16 * hi - (4 * i + 3) * he
    norm_num at hzero
  refine ⟨?_, ?_, ?_⟩
  · unfold wTwo
    apply (div_eq_iff hn).2
    linear_combination -4 * hi
  · unfold cuspU
    apply (div_eq_iff hn).2
    linear_combination -4 * hi
  · unfold cuspX
    rw [add_eq_zero_iff_eq_neg, ← neg_div]
    apply (eq_div_iff hu).2
    linear_combination 16 * hi

end Q494.Modular

