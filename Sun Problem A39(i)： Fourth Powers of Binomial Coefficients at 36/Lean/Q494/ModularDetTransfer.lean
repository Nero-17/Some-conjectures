import Mathlib

namespace Q494.Modular

open Polynomial

theorem detTransfer {R S ι : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R)
    (V : Matrix ι ι S) (b : ι → S) (hV : V.det ≠ 0)
    (h : V * M.map f = Matrix.diagonal b * V) :
    ∃ P : Polynomial R, (∏ i, (1 - C (b i) * X)) = P.map f := by
  refine ⟨(1 - (X : Polynomial R) • M.map C).det, ?_⟩
  have hv : (V.map C).det ≠ 0 := by
    change ((C : S →+* Polynomial S).mapMatrix V).det ≠ 0
    rw [← RingHom.map_det]
    simpa using hV
  have hm : V.map C * (M.map f).map C =
      (Matrix.diagonal b).map C * V.map C := by
    have hh := congrArg ((C : S →+* Polynomial S).mapMatrix) h
    rw [map_mul, map_mul] at hh
    exact hh
  have hi : V.map C * (1 - (X : Polynomial S) • (M.map f).map C) =
      Matrix.diagonal (fun i => 1 - C (b i) * X) * V.map C := by
    have hd : Matrix.diagonal (fun i => 1 - C (b i) * X) =
        1 - (X : Polynomial S) • (Matrix.diagonal b).map C := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [mul_comm (C (b i)) X]
      · simp [hij]
    rw [hd, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hm]
  have he := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at he
  have hp : (1 - (X : Polynomial S) • (M.map f).map C).det =
      (∏ i, (1 - C (b i) * X)) := mul_right_cancel₀ hv he
  rw [← hp]
  change _ = Polynomial.mapRingHom f _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

end Q494.Modular
