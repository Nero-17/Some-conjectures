import Q494.EtaXEval

namespace Q494.Eta.XCert

variable {R : Type*} [CommRing R] (q : R)

private def jet (n : ℕ) (f : ℕ → ℤ) : R :=
  evalInt q ((List.range n).map f)

private theorem jet_step (n : ℕ) (f : ℕ → ℤ) :
    jet q (n+1) f = (f 0 : R) + q * jet q n (fun i => f (i+1)) := by
  unfold jet
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalInt] <;> rfl

private theorem jet_zero (n : ℕ) : jet q n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet_step, ih]; simp

private theorem jet_linear (n : ℕ) (a : ℤ) (f g : ℕ → ℤ) :
    jet q n (fun i => a * f i + g i) = (a : R) * jet q n f + jet q n g := by
  induction n generalizing f g with
  | zero => simp [jet, evalInt]
  | succ n ih =>
    rw [jet_step, jet_step q n f, jet_step q n g,
      ih (fun i => f (i+1)) (fun i => g (i+1)), Int.cast_add, Int.cast_mul]
    ring

private theorem jet_get (n : ℕ) (z : R) (hz : z * q^n = 0) (b : List ℤ) :
    z * jet q n (fun i => b.getD i 0) = z * evalInt q b := by
  induction n generalizing z b with
  | zero => simp only [pow_zero, mul_one] at hz; simp [hz]
  | succ n ih =>
    cases b with
    | nil => simp [List.getD, jet_zero, evalInt]
    | cons x xs =>
      have ht : z*q*q^n = 0 := by rw [mul_assoc, ← pow_succ', hz]
      rw [jet_step, evalInt]
      have hi := ih (z*q) ht xs
      simp [List.getD] at hi ⊢
      linear_combination hi

private def coeff (a b : List ℤ) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i => a.getD i 0 * b.getD (n-i) 0).sum

private theorem coeff_step (x : ℤ) (xs b : List ℤ) (n : ℕ) :
    coeff (x :: xs) b (n+1) = x * b.getD (n+1) 0 + coeff xs b n := by
  unfold coeff
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp [Function.comp_def, List.getD, Nat.succ_sub_succ_eq_sub]

private theorem jet_conv (n : ℕ) (z : R) (hz : z * q^n = 0) (a b : List ℤ) :
    z * jet q n (coeff a b) = z * (evalInt q a * evalInt q b) := by
  induction n generalizing z a with
  | zero => simp only [pow_zero, mul_one] at hz; simp [hz]
  | succ n ih =>
    cases a with
    | nil =>
      have h : coeff [] b = fun _ => 0 := by
        funext i
        simp [coeff, List.getD]
      rw [h, jet_zero, evalInt, zero_mul]
    | cons x xs =>
      have ht : z*q*q^n = 0 := by rw [mul_assoc, ← pow_succ', hz]
      have hb := jet_get q (n+1) z hz b
      rw [jet_step] at hb
      have h0 : coeff (x :: xs) b 0 = x * b.getD 0 0 := by
        simp [coeff, List.getD]
      rw [jet_step, h0, Int.cast_mul, evalInt]
      simp only [coeff_step]
      rw [jet_linear q n x (fun i => b.getD (i+1) 0) (coeff xs b)]
      linear_combination (x : R) * hb + ih (z*q) ht xs

theorem evalInt_conv (hq : q^13 = 0) (a b : List ℤ) :
    evalInt q (conv a b) = evalInt q a * evalInt q b := by
  have h := jet_conv q 13 1 (by rw [one_mul, hq]) a b
  rw [one_mul, one_mul] at h
  exact h

end Q494.Eta.XCert
