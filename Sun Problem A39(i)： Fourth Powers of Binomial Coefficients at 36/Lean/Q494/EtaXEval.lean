import Q494.EtaXCert

namespace Q494.Eta.XCert

variable {R : Type*} [CommRing R] (q : R)

def evalInt : List ℤ → R
  | [] => 0
  | a :: t => (a : R) + q * evalInt t

theorem evalInt_shift (d : ℕ) (a : List ℤ) :
    evalInt q (List.replicate d 0 ++ a) = q ^ d * evalInt q a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, evalInt, ih, pow_succ, Int.cast_zero]
    ring

theorem evalInt_sub (a b : List ℤ) (h : a.length ≤ b.length) :
    evalInt q (List.zipWith (fun x y => x - y) a b) =
      evalInt q a - evalInt q b + q ^ a.length * evalInt q (b.drop a.length) := by
  induction a generalizing b with
  | nil => simp [evalInt]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp only [List.zipWith_cons_cons, evalInt, ih ys h, Int.cast_sub,
        List.length_cons, List.drop_succ_cons, pow_succ]
      ring

theorem euler_length (m n : ℕ) : (euler m n).length = 13 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [euler, factor]
    split
    · exact ih
    · simp only [List.length_zipWith, List.length_append, List.length_replicate, ih]
      omega

theorem evalInt_factor (hq : q ^ 13 = 0) (a : List ℤ) (ha : a.length = 13) (d : ℕ) :
    evalInt q (factor a d) = evalInt q a * (1 - q ^ d) := by
  rw [factor]
  split
  · rename_i hd
    have hz : q ^ d = 0 := by
      rw [← Nat.add_sub_of_le (show 13 ≤ d by omega), pow_add, hq, zero_mul]
    simp [hz]
  · have hl : a.length ≤ (List.replicate d (0 : ℤ) ++ a).length := by simp
    rw [evalInt_sub q _ _ hl, evalInt_shift, ha, hq]
    ring

theorem evalInt_euler (hq : q ^ 13 = 0) (m n : ℕ) :
    evalInt q (euler m n) = ∏ i ∈ Finset.range n, (1 - q ^ (m * (i + 1))) := by
  induction n with
  | zero =>
    have hz := evalInt_shift q 12 []
    simp only [List.append_nil, evalInt, mul_zero] at hz
    simp [euler, unitJet, evalInt, hz]
  | succ n ih =>
    rw [euler, evalInt_factor q hq _ (euler_length m n), ih, Finset.prod_range_succ]

end Q494.Eta.XCert
