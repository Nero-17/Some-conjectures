import Q494.DigitSeriesTaylor
import Q494.DoubleCast

namespace Q494
open PowerSeries Finset

theorem cusp_sparse_frob (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) :
    digitSparse p f = (PowerSeries.mk f)^p := by
  have hp := (Fact.out : p.Prime).pos
  letI : CharP (PowerSeries (ZMod p)) p := by
    constructor
    intro n
    constructor
    · intro h
      apply (ZMod.natCast_eq_zero_iff n p).mp
      simpa only [map_natCast, map_zero] using
        congrArg (PowerSeries.constantCoeff (R := ZMod p)) h
    · intro h
      simpa only [map_natCast, map_zero] using
        congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_zero_iff n p).mpr h)
  ext n
  let P : PowerSeries (ZMod p) := ∑ i ∈ range (n+1), C (f i) * X^i
  have hd : X^(n+1) ∣ PowerSeries.mk f - P := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    simp only [P, map_sub, coeff_mk, map_sum, coeff_C_mul]
    rw [sum_eq_single k]
    · simp [coeff_X_pow]
    · intro i _ hi
      simp [coeff_X_pow, hi, Ne.symm hi]
    · exact fun h => False.elim (h (mem_range.mpr hk))
  have hd' : X^(n+1) ∣ (PowerSeries.mk f)^p - P^p :=
    dvd_trans hd (sub_dvd_pow_sub_pow _ _ _)
  have he := PowerSeries.X_pow_dvd_iff.mp hd' n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  have hc (i : ℕ) : frobenius (PowerSeries (ZMod p)) p (C (f i)) = C (f i) := by
    rw [← ZMod.natCast_zmod_val (f i), map_natCast, map_natCast]
  change coeff n (digitSparse p f) = coeff n (frobenius (PowerSeries (ZMod p)) p P)
  simp only [P, map_sum, map_mul, hc, map_pow, coeff_C_mul, digitSparse, coeff_mk]
  simp only [frobenius_def, ← pow_mul]
  by_cases h : p ∣ n
  · obtain ⟨j, rfl⟩ := h
    rw [if_pos (dvd_mul_right p j), Nat.mul_div_cancel_left j hp, sum_eq_single j]
    · simp [coeff_X_pow]
    · intro i _ hij
      have hne : p*i ≠ p*j := fun h => hij (Nat.eq_of_mul_eq_mul_left hp h)
      simp [coeff_X_pow, hne, Ne.symm hne]
    · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left j hp))))
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun i _ => ?_
    have hne : n ≠ p*i := fun e => h ⟨i,e⟩
    simp [coeff_X_pow, hne, Ne.symm hne]

theorem cusp_dvd_red (p : ℕ) [Fact p.Prime] (F : PowerSeries (ZMod (p^2)))
    (h : PowerSeries.map (doubleRed p) F = 0) :
    (p : PowerSeries (ZMod (p^2))) ∣ F := by
  have hd (n : ℕ) : (p : ZMod (p^2)) ∣ coeff n F := by
    have he := congrArg (coeff n) h
    rw [coeff_map, map_zero] at he
    have hv : ((coeff n F).val : ZMod p) = 0 := by
      rw [← map_natCast (doubleRed p), ZMod.natCast_zmod_val, he]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hv
    refine ⟨(k : ZMod (p^2)), ?_⟩
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  choose g hg using hd
  refine ⟨PowerSeries.mk g, ?_⟩
  ext n
  rw [← map_natCast (PowerSeries.C (R := ZMod (p^2))), coeff_C_mul, coeff_mk, hg]

theorem cusp_frob (p : ℕ) [Fact p.Prime] (Z : PowerSeries (ZMod (p^2))) :
    (p : PowerSeries (ZMod (p^2))) ∣
      subst (X^p * (1 + (p : PowerSeries (ZMod (p^2)))*Z)) (PowerSeries.mk (franelCoeff (p^2))) -
      (PowerSeries.mk (franelCoeff (p^2)))^p := by
  have hp2 : (p : PowerSeries (ZMod (p^2)))^2 = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod (p^2))), ← map_pow,
      ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  rw [digit_series_taylor p (Fact.out : p.Prime).pos _ _ _ hp2]
  apply cusp_dvd_red
  have hz : (p : PowerSeries (ZMod p)) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_self, map_zero]
  rw [map_sub, map_add, map_mul, map_mul, map_natCast, hz, zero_mul, zero_mul,
    add_zero, map_pow, sub_eq_zero]
  let f := fun n => doubleRed p (franelCoeff (p^2) n)
  have hm : PowerSeries.map (doubleRed p) (PowerSeries.mk (franelCoeff (p^2))) =
      PowerSeries.mk f := by ext n; simp [coeff_map, f]
  rw [hm, ← cusp_sparse_frob]
  ext n
  by_cases hn : p ∣ n <;> simp [coeff_map, digitSparse, f, hn]

end Q494


