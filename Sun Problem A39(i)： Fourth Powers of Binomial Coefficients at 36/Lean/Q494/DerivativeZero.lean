import Mathlib

namespace Q494
open Polynomial

theorem derivative_zero_of_iterates {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (A : Polynomial K) (a : K) (hd : A.natDegree < p)
    (h : ∀ n : ℕ, ((Polynomial.derivative^[n]) A).eval a = 0) : A = 0 := by
  have vanish : ∀ m : ℕ, ∀ B : Polynomial K, B.natDegree ≤ m → m < p →
      (∀ n : ℕ, ((Polynomial.derivative^[n]) B).eval a = 0) → B = 0 := by
    intro m
    induction m with
    | zero =>
      intro B hb _ he
      have eq : B = C (B.coeff 0) := by
        ext n
        cases n with
        | zero => simp
        | succ n => rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < n + 1)]
                    simp
      have ev : B.eval a = 0 := he 0
      rw [eq, eval_C] at ev
      rw [eq, ev, map_zero]
    | succ m ih =>
      intro B hb hp he
      have d : derivative B = 0 := by
        refine ih (derivative B) ?_ (by omega) ?_
        · apply natDegree_le_iff_coeff_eq_zero.mpr
          intro n hn
          rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt
            (by omega : B.natDegree < n + 1), zero_mul]
        · intro n
          simpa only [Function.iterate_succ_apply] using he (n + 1)
      have eq : B = C (B.coeff 0) := by
        ext n
        cases n with
        | zero => simp
        | succ n =>
          have hz : B.coeff (n + 1) = 0 := by
            by_cases hn : B.natDegree < n + 1
            · exact coeff_eq_zero_of_natDegree_lt hn
            have nonzero : ((n + 1 : ℕ) : K) ≠ 0 := by
              intro bad
              have dvd := (CharP.cast_eq_zero_iff K p (n + 1)).mp bad
              have := Nat.le_of_dvd (Nat.succ_pos n) dvd
              omega
            have hc := congrArg (fun f : Polynomial K => f.coeff n) d
            simp only [coeff_derivative, coeff_zero] at hc
            exact (mul_eq_zero.mp hc).resolve_right (by simpa using nonzero)
          simp [hz]
      have ev : B.eval a = 0 := he 0
      rw [eq, eval_C] at ev
      rw [eq, ev, map_zero]
  exact vanish A.natDegree A le_rfl hd h

end Q494
