import Mathlib

namespace Q494
open Polynomial

theorem wm_root_cancel {K : Type*} [Field K] (m : ℕ) (A B : K[X])
    (h : X ^ m ∣ A * B) (hb : B.coeff 0 ≠ 0) : X ^ m ∣ A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h ⊢
    have hx : X ∣ A * B := dvd_trans (dvd_mul_right _ _) h
    have ha : X ∣ A := (prime_X.dvd_or_dvd hx).resolve_right
      (fun hd => hb (X_dvd_iff.mp hd))
    obtain ⟨C, rfl⟩ := ha
    rw [mul_assoc] at h
    exact mul_dvd_mul_left _ (ih C ((mul_dvd_mul_iff_left (X_ne_zero (R := K))).mp h))

theorem wm_root {K : Type*} [Field K] (m : ℕ) (W T D F : K[X])
    (h : X ^ m ∣ (W ^ 2 - T ^ 2) * D * F ^ 2)
    (hD : D.coeff 0 ≠ 0) (hF : F.coeff 0 ≠ 0)
    (hplus : (W + T).coeff 0 ≠ 0) (hd : (W - T).natDegree < m) : W = T := by
  have hf2 : (F ^ 2).coeff 0 ≠ 0 := by
    intro hz
    exact hF (X_dvd_iff.mp (prime_X.dvd_of_dvd_pow (X_dvd_iff.mpr hz)))
  have hs := wm_root_cancel m _ _ (wm_root_cancel m _ _ h hf2) hD
  rw [show W ^ 2 - T ^ 2 = (W - T) * (W + T) by ring] at hs
  have hw := wm_root_cancel m _ _ hs hplus
  by_contra hne
  have hl := natDegree_le_of_dvd hw (sub_ne_zero.mpr hne)
  rw [natDegree_X_pow] at hl
  exact (not_lt_of_ge hl) hd

end Q494
