import Q494.EtaXConv

namespace Q494.Eta.XCert

variable {R : Type*} [CommRing R] (q : R)

private theorem eval_cut (n : ℕ) (v : R) (a : List ℤ) (h : v*q^n = 0) :
    v * evalInt q (a.take n) = v * evalInt q a := by
  induction n generalizing a v with
  | zero =>
    simp only [pow_zero, mul_one] at h
    simp [h]
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons a as =>
      have h' : v*q*q^n = 0 := by rw [mul_assoc, ← pow_succ', h]
      rw [List.take_succ_cons, evalInt, evalInt, mul_add, mul_add,
        ← mul_assoc, ← mul_assoc, ih (v*q) as h']

private theorem zip_eval (a b : List ℤ) (m n : ℤ) (h : a.length = b.length) :
    evalInt q (List.zipWith (fun x y => m*x+n*y) a b) =
      (m:R)*evalInt q a + (n:R)*evalInt q b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [evalInt]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, evalInt, Int.cast_add, Int.cast_mul, ih bs h]
      ring

private theorem zip_eval13 (hq : q^13 = 0) (a b : List ℤ) (m n : ℤ)
    (ha : 13 ≤ a.length) (hb : 13 ≤ b.length) :
    evalInt q (List.zipWith (fun x y => m*x+n*y) a b) =
      (m:R)*evalInt q a + (n:R)*evalInt q b := by
  have he (v : List ℤ) : evalInt q (v.take 13) = evalInt q v := by
    simpa using eval_cut q 13 1 v (by simp [hq])
  have heq : (a.take 13).length = (b.take 13).length := by
    simp [List.length_take, min_eq_left ha, min_eq_left hb]
  have hh := zip_eval q (a.take 13) (b.take 13) m n heq
  have ht (k : ℕ) (u v : List ℤ) :
      List.zipWith (fun x y => m*x+n*y) (u.take k) (v.take k) =
      (List.zipWith (fun x y => m*x+n*y) u v).take k := by
    induction k generalizing u v with
    | zero => simp
    | succ k ih => cases u <;> cases v <;> simp [ih]
  rw [he a, he b, ht, he] at hh
  exact hh

theorem eval_cleared (hq : q^13 = 0) (a b : List ℤ) (h : cleared a b) :
    evalInt q qX * (evalInt q a * evalInt q b) =
      evalInt q a ^ 2 + 6*q*(evalInt q a*evalInt q b) + 25*q^2*evalInt q b^2 := by
  have hlen (x y : List ℤ) : (conv x y).length = 13 := by simp [conv]
  have h₁ := zip_eval13 q hq (0 :: conv a b) (0 :: 0 :: conv b b) 6 25
    (by simp [hlen]) (by simp [hlen])
  have h₂ := zip_eval13 q hq (conv a a)
    (List.zipWith (fun x y => 6*x+25*y) (0 :: conv a b) (0 :: 0 :: conv b b)) 1 1
    (by simp [hlen]) (by simp [hlen])
  simp only [one_mul, Int.cast_one] at h₂
  unfold cleared at h
  have ht := congrArg (evalInt q) h
  rw [h₂, h₁] at ht
  simp only [evalInt_conv q hq, evalInt, Int.cast_zero, zero_add, Int.cast_ofNat] at ht
  rw [ht]
  ring

def eulerValue (m : ℕ) : R :=
  ∏ i ∈ Finset.range 12, (1 - q ^ (m * (i + 1)))

theorem eta_X_unique (hq : q^13 = 0) (x : R)
    (a b : R)
    (ha : a = (eulerValue q 1 * eulerValue q 2)^2)
    (hb : b = (eulerValue q 5 * eulerValue q 10)^2)
    (hu : IsUnit (a*b))
    (hx : x * (a*b) = a^2 + 6*q*(a*b) + 25*q^2*b^2) :
    x = evalInt q qX := by
  have h := eval_cleared q hq _ _ (eta_X_expansion (n := 12) le_rfl)
  have hA : evalInt q (numerator 12) = a := by
    simp only [numerator, evalInt_conv q hq, evalInt_euler q hq, ha, eulerValue, pow_two]
  have hB : evalInt q (denominator 12) = b := by
    simp only [denominator, evalInt_conv q hq, evalInt_euler q hq, hb, eulerValue, pow_two]
  rw [hA, hB] at h
  exact hu.mul_left_inj.mp (hx.trans h.symm)

end Q494.Eta.XCert
