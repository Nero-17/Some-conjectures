import SieveMultiples
import Mathlib.Data.Nat.Prime.Defs

namespace Sun.Sieve

private theorem or_fold_spec (f : Nat → Nat) (ds : List Nat) (i : Nat) :
    (ds.foldr (fun d acc => f d ||| acc) 0).testBit i = true ↔
    ∃ d ∈ ds, (f d).testBit i = true := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff, ih]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact ⟨d, List.mem_cons.mpr (.inl rfl), h⟩
      · exact ⟨e, List.mem_cons.mpr (.inr he), h⟩
    · rintro ⟨e, he, h⟩
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact .inl h
      · exact .inr ⟨e, he, h⟩

private theorem listed_two_le {d : Nat} (h : d ∈ factors) : 2 ≤ d :=
  of_decide_eq_true (List.all_eq_true.mp raw_check.2.2.1 d h)

private theorem three_bit (i : Nat) : (3 : Nat).testBit i = true ↔ i < 2 := by
  have h : (3 : Nat).testBit i = decide (i < 2) := Nat.testBit_two_pow_sub_one 2 i
  rw [h, decide_eq_true_eq]

private theorem rejected_sound {i : Nat} (h : (3 ||| M).testBit i = true) :
    i ≤ limit ∧ ¬ Nat.Prime i := by
  rw [Nat.testBit_or, Bool.or_eq_true_iff, three_bit] at h
  rcases h with hi | h
  · exact ⟨hi.le.trans (by decide : 2 ≤ limit), fun hp => (Nat.not_le_of_gt hi) hp.two_le⟩
  · obtain ⟨d, hd, hb⟩ := (or_fold_spec factorMask factors i).mp h
    obtain ⟨hil, k, hk, he⟩ := (factorMask_spec d i (listed_two_le hd)).mp hb
    refine ⟨hil, fun hp => ?_⟩
    have hd2 := listed_two_le hd
    have hmul := Nat.mul_le_mul_right d hk
    rw [Nat.two_mul] at hmul
    have hlt : d < i := by omega
    exact (Nat.prime_def_lt'.mp hp).2 d hd2 hlt ⟨k, he.trans (Nat.mul_comm k d)⟩

/-- The low-bit coverage test forces every small prime to occur in the list. -/
private theorem listed_small_prime {p : Nat} (hp : Nat.Prime p) (hlt : p < 3188) :
    p ∈ factors := by
  have h := congrArg (fun n : Nat => n.testBit p) raw_check.2.2.2.1
  have hcov : ((3 ||| M) ||| W).testBit p = true := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_sub_one, decide_eq_true hlt, Bool.true_and] using h
  rw [Nat.testBit_or, Bool.or_eq_true_iff] at hcov
  have hw := hcov.resolve_left (fun hb => (rejected_sound hb).2 hp)
  obtain ⟨d, hd, hdp⟩ := (or_fold_spec (fun d => 1 <<< d) factors p).mp hw
  change ((1 : Nat) <<< d).testBit p = true at hdp
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hdp
  exact hdp ▸ hd

private theorem rejected_complete {i : Nat} (hil : i ≤ limit) (hn : ¬ Nat.Prime i) :
    (3 ||| M).testBit i = true := by
  rw [Nat.testBit_or, Bool.or_eq_true_iff, three_bit]
  rcases Nat.lt_or_ge i 2 with h | h
  · exact .inl h
  · have hi : 0 < i := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    have hp : Nat.Prime i.minFac := Nat.minFac_prime (by omega)
    have hlt : i.minFac < 3188 := by
      by_contra hbad
      have hge : 3188 ≤ i.minFac := Nat.le_of_not_gt hbad
      have hs := (Nat.minFac_sq_le_self hi hn).trans hil
      rw [pow_two] at hs
      exact (by decide : ¬ (3188 : Nat) * 3188 ≤ limit) ((Nat.mul_le_mul hge hge).trans hs)
    refine .inr ((or_fold_spec factorMask factors i).mpr
      ⟨i.minFac, listed_small_prime hp hlt, (factorMask_spec i.minFac i hp.two_le).mpr ?_⟩)
    exact ⟨hil, i / i.minFac, hp.two_le.trans (Nat.minFac_le_div hi hn),
      (Nat.div_mul_cancel (Nat.minFac_dvd i)).symm⟩

private theorem lowMask_spec (i : Nat) : lowMask.testBit i = true ↔ i ≤ limit := by
  rw [lowMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq]
  exact Nat.lt_succ_iff

private theorem xor_subset (a b : Bool) (h : b = true → a = true) :
    (a ^^ b) = true ↔ a = true ∧ ¬ b = true := by
  cases a <;> cases b <;> simp_all

/-- Every bit of the checked sieve, including the zero padding beyond its upper bound. -/
theorem P_spec (i : Nat) : P.testBit i = true ↔ i ≤ limit ∧ Nat.Prime i := by
  have hsub : (3 ||| M).testBit i = true → lowMask.testBit i = true :=
    fun hb => (lowMask_spec i).mpr (rejected_sound hb).1
  rw [P, Nat.testBit_xor, xor_subset _ _ hsub, lowMask_spec]
  constructor
  · rintro ⟨hil, hnot⟩
    exact ⟨hil, Classical.byContradiction fun hn => hnot (rejected_complete hil hn)⟩
  · rintro ⟨hil, hp⟩
    exact ⟨hil, fun hb => (rejected_sound hb).2 hp⟩

end Sun.Sieve
