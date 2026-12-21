import Q494.ModularSlash
import Q494.ModularLevel

namespace Q494.Modular
open Polynomial
noncomputable section
set_option maxHeartbeats 1800000

def inertSym (k : ℕ) (N : ℂ → ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  (∏ i, (C ((31 : ℂ)^k)*X - C ((31 : ℂ)^k*slashEven k N (hecke 31 i) z))).coeff d

private theorem scale_aux {ι : Type} (c a : ℂ) (f g : ι → ℂ)
    (h : ∀ i, a * f i = g i) (s : Finset ι) (d : ℕ) :
    (a^(s.card-d) * (∏ i ∈ s, (C c*X - C (c*f i))).coeff d =
      (∏ i ∈ s, (C c*X - C (c*g i))).coeff d) ∧
    (s.card < d → (∏ i ∈ s, (C c*X - C (c*f i))).coeff d = 0) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    constructor
    · cases d <;> simp
    · intro hd
      rw [Finset.prod_empty, coeff_one]
      simp at hd
      simp [hd.ne', hd.ne]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.prod_insert hi]
    cases d with
    | zero =>
      simp only [sub_mul, mul_assoc (C _) X, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
        Nat.sub_zero, pow_succ]
      have e := (ih 0).1
      simp only [Nat.sub_zero] at e
      constructor
      · rw [← e, ← h i]
        ring
      · omega
    | succ d =>
      simp only [sub_mul, mul_assoc (C _) X, coeff_sub, coeff_C_mul, coeff_X_mul,
        Nat.succ_sub_succ_eq_sub]
      constructor
      · rw [← (ih d).1, ← (ih (d+1)).1, ← h i]
        by_cases hd : s.card < d+1
        · rw [(ih (d+1)).2 hd]
          ring
        · rw [show s.card - d = s.card - (d+1) + 1 by omega, pow_succ]
          ring
      · intro hd
        rw [(ih d).2 (by omega), (ih (d+1)).2 (by omega)]
        ring

private theorem card_branches : (Finset.univ : Finset (Option (ZMod 31))).card = 32 := by
  simp [ZMod.card]

theorem inertSym_scale (k : ℕ) (N : ℂ → ℂ) (d : ℕ) (w z a : ℂ)
    (σ : Equiv.Perm (Option (ZMod 31)))
    (h : ∀ i, a * slashEven k N (hecke 31 i) w = slashEven k N (hecke 31 (σ i)) z) :
    a^(32-d) * inertSym k N d w = inertSym k N d z := by
  have e := (scale_aux ((31 : ℂ)^k) a (fun i => slashEven k N (hecke 31 i) w)
    (fun i => slashEven k N (hecke 31 (σ i)) z) h Finset.univ d).1
  rw [card_branches, Equiv.prod_comp σ (fun i =>
    C ((31 : ℂ)^k)*X - C ((31 : ℂ)^k*slashEven k N (hecke 31 i) z))] at e
  exact e

theorem inertSym_coeff (k : ℕ) (N : ℂ → ℂ) (d : ℕ) (z a : ℂ) (ha : a ≠ 0) :
    (∏ i, (C ((31 : ℂ)^k)*X -
      C ((31 : ℂ)^k*(slashEven k N (hecke 31 i) z / a^k)))).coeff d =
      inertSym k N d z / a^(k*(32-d)) := by
  rw [eq_div_iff (pow_ne_zero _ ha), mul_comm, pow_mul]
  have e := (scale_aux ((31 : ℂ)^k) (a^k)
    (fun i => slashEven k N (hecke 31 i) z / a^k)
    (fun i => slashEven k N (hecke 31 i) z)
    (fun i => by field_simp) Finset.univ d).1
  rw [card_branches] at e
  exact e

theorem inertSym_diff (k : ℕ) (N : ℂ → ℂ) (d : ℕ) (z : ℂ)
    (h : ∀ i, DifferentiableAt ℂ (slashEven k N (hecke 31 i)) z) :
    DifferentiableAt ℂ (inertSym k N d) z := by
  classical
  unfold inertSym
  generalize (Finset.univ : Finset (Option (ZMod 31))) = s
  induction s using Finset.induction_on generalizing d with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert i s hi ih =>
    cases d with
    | zero =>
      simp only [Finset.prod_insert hi, sub_mul, mul_assoc (C _) X, coeff_sub, coeff_C_mul,
        coeff_X_mul_zero]
      exact (differentiableAt_const _).sub
        (((differentiableAt_const _).mul (h i)).mul (ih 0))
    | succ d =>
      simp only [Finset.prod_insert hi, sub_mul, mul_assoc (C _) X, coeff_sub, coeff_C_mul,
        coeff_X_mul]
      exact ((differentiableAt_const _).mul (ih d)).sub
        (((differentiableAt_const _).mul (h i)).mul (ih (d+1)))

end
end Q494.Modular

