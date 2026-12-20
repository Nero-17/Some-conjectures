import Mathlib

namespace Q494
open Polynomial

theorem schwarz_den_unit {K : Type*} [Field K] [IsAlgClosed K]
    (A B : Polynomial K) (hcop : IsCoprime A B) (hB : B ≠ 0)
    (h : ∀ a : K, B.eval a = 0 → A.eval a = 0) :
    IsUnit B := by
  have hdeg : B.natDegree = 0 := by
    by_contra hn
    have hd : B.degree ≠ 0 := by
      intro he
      exact hn (by unfold Polynomial.natDegree; rw [he]; rfl)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root B (by first | exact hd | exact hn | omega)
    change B.eval a = 0 at ha
    obtain ⟨U, V, huv⟩ := hcop
    have he := congrArg (Polynomial.eval a) huv
    simp [ha, h a ha] at he
  have hc : B = C (B.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hn : B.coeff 0 ≠ 0 := by
    intro hz
    exact hB (hc.trans (by rw [hz, map_zero]))
  rw [hc]
  exact (isUnit_iff_ne_zero.mpr hn).map C

theorem schwarz_den {K : Type*} [Field K] [IsAlgClosed K]
    (A B : Polynomial K) (hcop : IsCoprime A B) (hB : B ≠ 0)
    (h : ∀ a : K, B.eval a = 0 → A.eval a = 0) :
    ∃ P : Polynomial K, A = P*B := by
  have hdiv : B ∣ A := (schwarz_den_unit A B hcop hB h).dvd
  obtain ⟨P, hp⟩ := hdiv
  exact ⟨P, hp.trans (mul_comm B P)⟩

theorem schwarz_eval_cusp {K L : Type*} [Field K] [Field L]
    (ι : PowerSeries K →+* L) (P : Polynomial K) :
    P.eval₂ (ι.comp PowerSeries.C) (ι PowerSeries.X) = ι (P : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [RingHom.comp_apply, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

end Q494
