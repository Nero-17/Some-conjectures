import Mathlib

namespace Q494.Eta

noncomputable section

def uOfH (h : ℂ) := h * (h + 5) / (h + 4)
def xOfU (u : ℂ) := u + 6 + 25 / u
def wTwo (h : ℂ) := -4 * (h + 5) / (h + 4)

theorem wTwo_shift (h : ℂ) (d : h + 4 ≠ 0) :
    wTwo h + 4 = -4 / (h + 4) := by
  unfold wTwo
  field_simp <;> ring

theorem u_wTwo (h : ℂ) (d : h + 4 ≠ 0) :
    uOfH (wTwo h) = uOfH h := by
  unfold uOfH
  rw [wTwo_shift h d]
  unfold wTwo
  field_simp <;> ring

theorem u_wTen (h : ℂ) (z : h ≠ 0) (e : h + 5 ≠ 0) :
    uOfH (20 / h) = 25 / uOfH h := by
  unfold uOfH
  have hd : 20 / h + 4 = 4 * (h + 5) / h := by field_simp <;> ring
  rw [hd, show 25 / (h * (h + 5) / (h + 4)) =
    25 * (h + 4) / (h * (h + 5)) from div_div_eq_mul_div _ _ _]
  field_simp <;> ring

theorem x_invariant (u : ℂ) : xOfU (25 / u) = xOfU u := by
  unfold xOfU
  rw [div_div_eq_mul_div]
  ring

theorem h_branch (h : ℂ) (d : h + 4 ≠ 0) :
    (uOfH h)^2 + 6 * uOfH h + 25 =
      ((h + 4)^2 + 4)^2 / (h + 4)^2 := by
  unfold uOfH
  field_simp <;> ring

theorem u_branch (u : ℂ) (z : u ≠ 0) :
    xOfU u - 16 = (u - 5)^2 / u ∧ xOfU u + 4 = (u + 5)^2 / u := by
  unfold xOfU
  constructor <;> field_simp <;> ring

theorem discriminant (u : ℂ) (z : u ≠ 0) (d : xOfU u ≠ 0) :
    (1 - 16 * (1 / xOfU u)) * (1 + 4 * (1 / xOfU u)) =
      (1 / xOfU u)^2 * (u - 25 / u)^2 := by
  have hx : (xOfU u - 16) * (xOfU u + 4) = (u - 25 / u)^2 := by
    rw [(u_branch u z).1, (u_branch u z).2]
    field_simp <;> ring
  rw [← hx]
  field_simp <;> ring

end
end Q494.Eta
