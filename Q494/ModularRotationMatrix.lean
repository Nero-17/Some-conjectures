import Q494.ModularDetTransfer

namespace Q494.Modular

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

/-- Multiplication in the power basis subject to Z^p = q. -/
def rotationMatrix (hp : 0 < p) (q : R) (a : Fin p → R) : Matrix (Fin p) (Fin p) R :=
  fun i j => ∑ k : Fin p, if i = ⟨(k.val+j.val)%p, Nat.mod_lt _ hp⟩
    then a k * q^((k.val+j.val)/p) else 0

theorem rotationMatrix_eigen (hp : 0 < p) (f : R →+* S) (q : R) (a : Fin p → R)
    (z : Fin p → S) (hz : ∀ i, (z i)^p = f q) :
    Matrix.vandermonde z * (rotationMatrix hp q a).map f =
    Matrix.diagonal (fun i => ∑ k : Fin p, f (a k) * (z i)^k.val) *
      Matrix.vandermonde z := by
  classical
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.map_apply, rotationMatrix, map_sum, Finset.mul_sum,
    Matrix.vandermonde_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (⟨(k.val+j.val)%p, Nat.mod_lt _ hp⟩ : Fin p)]
  · simp only [if_true, map_mul, map_pow, ← hz i, ← pow_mul]
    calc
      _ = f (a k) * (z i)^((k.val+j.val)%p + p*((k.val+j.val)/p)) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.mod_add_div, pow_add, mul_assoc]
  · intro l _ hl
    rw [if_neg hl, map_zero, mul_zero]
  · simp

theorem rotationMatrix_integral [IsDomain S] (hp : 0 < p)
    (f : R →+* S) (q : R) (a : Fin p → R) (z : Fin p → S)
    (hz : ∀ i, (z i)^p = f q) (hV : (Matrix.vandermonde z).det ≠ 0) :
    ∃ P : Polynomial R, (∏ i, (1 - Polynomial.C
      (∑ k : Fin p, f (a k) * (z i)^k.val) * Polynomial.X)) = P.map f :=
  detTransfer f (rotationMatrix hp q a) (Matrix.vandermonde z) _ hV
    (rotationMatrix_eigen hp f q a z hz)

end Q494.Modular
