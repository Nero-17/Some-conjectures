import Mathlib
import Q494.PhiFrob

noncomputable section
namespace Q494.Puiseux67

variable {K : Type*} [Field K]

/-- With t³ = q, substitute z t into the series with principal part t⁻¹. -/
def branch (x : LaurentSeries K) (z : K) : LaurentSeries K :=
  HahnSeries.single (-1 : ℤ) z⁻¹ +
    ((PowerSeries.mk fun n => x.coeff (n : ℤ) * z ^ n : PowerSeries K) : LaurentSeries K)

theorem branch_negative (x : LaurentSeries K) (z : K) (n : ℤ) (hn : n < 0) :
    (branch x z).coeff n = if n = -1 then z⁻¹ else 0 := by
  by_cases h : n = -1
  · subst n
    simp [branch, HahnSeries.coeff_single, PowerSeries.coeff_coe]
  · simp [branch, HahnSeries.coeff_single, PowerSeries.coeff_coe, hn, h, Ne.symm h]

theorem branch_regular (x : LaurentSeries K) (z : K) (n : ℕ) :
    (branch x z).coeff (n : ℤ) = x.coeff (n : ℤ) * z ^ n := by
  have h : (n : ℤ) ≠ -1 := by omega
  simp [branch, HahnSeries.coeff_single, PowerSeries.coeff_coe, h, Ne.symm h]

/-- The least exponent measured in q, including its normalization by 3. -/
theorem branch_valuation (x : LaurentSeries K) {z : K} (hz : z ≠ 0) :
    IsLeast {r : ℚ | ∃ n : ℤ, (branch x z).coeff n ≠ 0 ∧ r = (n : ℚ) / 3}
      (-1 / 3) := by
  constructor
  · refine ⟨-1, ?_, by norm_num⟩
    rw [branch_negative x z _ (by decide), if_pos rfl]
    exact inv_ne_zero hz
  · rintro r ⟨n, hn, rfl⟩
    have h : (-1 : ℤ) ≤ n := by
      by_contra! h
      exact hn (by rw [branch_negative x z n (by omega), if_neg (by omega)])
    have hq : (-1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
    linarith

theorem branches_distinct (x : LaurentSeries K) {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (fun j : Fin 3 => branch x (ζ ^ j.val)) := by
  intro i j hij
  have h := congrArg (fun y : LaurentSeries K => y.coeff (-1)) hij
  change (branch x (ζ ^ i.val)).coeff (-1) = (branch x (ζ ^ j.val)).coeff (-1) at h
  rw [branch_negative _ _ _ (by decide), branch_negative _ _ _ (by decide),
    if_pos rfl, if_pos rfl] at h
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt (inv_injective h))

theorem branch_coeff (x : LaurentSeries K) (hx : x.coeff (-1) = 1)
    (hbelow : ∀ n : ℤ, n < -1 → x.coeff n = 0) (z : K) (n : ℤ) :
    (branch x z).coeff n = x.coeff n * z ^ n := by
  by_cases hn : n < 0
  · rw [branch_negative x z n hn]
    by_cases he : n = -1
    · subst n
      simp [hx]
    · rw [if_neg he, hbelow n (by omega), zero_mul]
  · have e : n = (n.toNat : ℤ) := by omega
    rw [e, branch_regular, zpow_natCast]

open HahnSeries Finset PhiEisenstein

def twist (z : K) (x : LaurentSeries K) : LaurentSeries K where
  coeff n := x.coeff n * z ^ n
  isPWO_support' := x.isPWO_support.mono (by
    intro n hn
    change x.coeff n * z ^ n ≠ 0 at hn
    exact left_ne_zero_of_mul hn)

theorem twist_coeff (z : K) (x : LaurentSeries K) (n : ℤ) :
    (twist z x).coeff n = x.coeff n * z ^ n := rfl

def rotate (z : K) (hz : z ≠ 0) : LaurentSeries K →+* LaurentSeries K where
  toFun := twist z
  map_zero' := by ext n; simp [twist_coeff]
  map_one' := by
    ext n
    by_cases h : n = 0 <;> simp [twist_coeff, coeff_one, h]
  map_add' x y := by ext n; simp [twist_coeff, add_mul]
  map_mul' x y := by
    ext n
    rw [twist_coeff, coeff_mul, coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr
    · ext ij
      simp [mem_support, twist_coeff, zpow_ne_zero _ hz]
    · intro ij hij
      have he : ij.1 + ij.2 = n := by
        simp at hij
        tauto
      rw [twist_coeff, twist_coeff, ← he, zpow_add₀ hz]
      ring

theorem rotate_expand (x : LaurentSeries K) {z : K} (hz : z ≠ 0) (hc : z ^ 3 = 1) :
    rotate z hz (laurentExpand 3 (by decide) x) = laurentExpand 3 (by decide) x := by
  ext n
  change (laurentExpand 3 (by decide) x).coeff n * z ^ n = _
  by_cases hd : (3 : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have h3 : z ^ (3 : ℤ) = 1 := by exact_mod_cast hc
    rw [zpow_mul, h3, one_zpow, mul_one]
  · rw [expand_coeff_zero 3 (by decide) x hd, zero_mul]

theorem branch_phi (x : LaurentSeries K) (hx : x.coeff (-1) = 1)
    (hbelow : ∀ n : ℤ, n < -1 → x.coeff n = 0)
    (hphi : Newton.phi x (laurentExpand 3 (by decide) x) = 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (j : Fin 3) :
    Newton.phi (laurentExpand 3 (by decide) x) (branch x (ζ ^ j.val)) = 0 := by
  have hz : ζ ^ j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by decide))
  have hc : (ζ ^ j.val) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have he : rotate (ζ ^ j.val) hz x = branch x (ζ ^ j.val) := by
    ext n
    exact (branch_coeff x hx hbelow _ n).symm
  have hr := congrArg (rotate (ζ ^ j.val) hz) hphi
  rw [Newton.map_phi, rotate_expand x hz hc, he, map_zero] at hr
  rw [← hr]
  unfold Newton.phi
  ring

end Q494.Puiseux67

