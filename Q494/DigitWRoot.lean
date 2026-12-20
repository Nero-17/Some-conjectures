import Q494.DoubleJoin

namespace Q494

theorem digit_root_ratio (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (S T : PowerSeries (ZMod p)) (hs : S^2 = franelD PowerSeries.X)
    (ht : T^2 = franelD (PowerSeries.X^p))
    (hs0 : PowerSeries.constantCoeff S = 1)
    (ht0 : PowerSeries.constantCoeff T = 1) :
    T = S * (franelD PowerSeries.X)^((p-1)/2) := by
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
  have hf := congrArg (frobenius (PowerSeries (ZMod p)) p) hs
  simp only [franelD, map_pow, map_sub, map_one, map_mul, map_ofNat] at hf
  have he : T^2 = (S^p)^2 := ht.trans hf.symm
  have hz : (T - S^p) * (T + S^p) = 0 := by
    linear_combination he
  have hne : T + S^p ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.constantCoeff (R := ZMod p)) h
    rw [map_add, map_pow, ht0, hs0, one_pow, map_zero] at h0
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h0
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hexp : p = 1 + 2 * ((p-1)/2) := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne), ← hs,
    ← pow_mul, ← pow_succ', show 2 * ((p-1)/2) + 1 = p by omega]

end Q494


