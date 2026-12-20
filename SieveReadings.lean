import SieveCounts

namespace Sun.Sieve

private theorem bit_is_true (b : Bool) : b.toNat = 1 → b = true := by
  cases b <;> decide

private theorem prime_of_reading (p : Nat) (h : readBit P p = 1) : Nat.Prime p :=
  ((P_spec p).mp (bit_is_true _ ((readBit_spec P p).symm.trans h))).2

private theorem count_of_reading (r i x c : Nat)
    (bounds : r < 32 ∧ i < 317515 ∧ 32 * i + r ≤ limit ∧ 32 * i + r = x)
    (h : lane (T (r + 1)) i = c) : Nat.primeCounting x = c :=
  (congrArg Nat.primeCounting bounds.2.2.2.symm).trans
    ((T_count r i bounds.1 bounds.2.1 bounds.2.2.1).symm.trans h)

theorem endpoint_prime : Nat.Prime 8960453 :=
  prime_of_reading 8960453 raw_check.2.2.2.2.2.2.2.1

theorem endpoint_count : Nat.primeCounting 8960453 = 600000 :=
  count_of_reading 5 280014 8960453 600000 (by decide +kernel)
    raw_check.2.2.2.2.2.2.2.2.1

theorem p_star : Nat.Prime 7549211 :=
  prime_of_reading 7549211 raw_check.2.1.1

theorem counts_star :
    Nat.primeCounting 7549211 = 511371 ∧
    Nat.primeCounting 8149211 = 549092 ∧
    Nat.primeCounting 8749211 = 586808 :=
  ⟨count_of_reading 27 235912 7549211 511371 (by decide +kernel) raw_check.2.1.2.1,
   count_of_reading 27 254662 8149211 549092 (by decide +kernel) raw_check.2.1.2.2.1,
   count_of_reading 27 273412 8749211 586808 (by decide +kernel) raw_check.2.1.2.2.2.1⟩

end Sun.Sieve
