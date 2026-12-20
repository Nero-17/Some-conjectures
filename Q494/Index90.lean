import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Q494.Defs

open CongruenceSubgroup
open scoped MatrixGroups

namespace Q494

private def index90Rep : Fin 18 → SL(2, ℤ) :=
  ![⟨!![1,0;0,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;1,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;2,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;3,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;4,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;5,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;6,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;7,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;8,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![1,0;9,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![2,1;1,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![2,1;3,2], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![2,1;5,3], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![2,1;7,4], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![2,1;9,5], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![5,-1;1,0], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![5,2;2,1], by norm_num [Matrix.det_fin_two]⟩,
    ⟨!![0,-1;1,0], by norm_num [Matrix.det_fin_two]⟩]

private theorem index90Cover :
    ∀ a c : ZMod 10, ∃ i : Fin 18,
      (↑((index90Rep i).val 0 0) : ZMod 10) * c -
        ↑((index90Rep i).val 1 0) * a = 0 := by
  set_option maxHeartbeats 4000000 in
    decide +kernel

private theorem index90Distinct :
    ∀ i j : Fin 18,
      (↑((index90Rep i).val 0 0) : ZMod 10) * ↑((index90Rep j).val 1 0) -
        ↑((index90Rep i).val 1 0) * ↑((index90Rep j).val 0 0) = 0 → i = j := by
  set_option maxHeartbeats 4000000 in
    decide +kernel

private theorem index90Eq (x y : SL(2, ℤ)) :
    (QuotientGroup.mk x : SL(2, ℤ) ⧸ Gamma0 10) = QuotientGroup.mk y ↔
      (↑(x.val 0 0) : ZMod 10) * ↑(y.val 1 0) - ↑(x.val 1 0) * ↑(y.val 0 0) = 0 := by
  rw [QuotientGroup.eq]
  change (↑((x⁻¹ * y).val 1 0) : ZMod 10) = 0 ↔ _
  have h : (x⁻¹ * y).val 1 0 = x.val 0 0 * y.val 1 0 - x.val 1 0 * y.val 0 0 := by
    have hd := x.property
    change x.val.det = 1 at hd
    rw [Matrix.det_fin_two] at hd
    have he : x.val * (x⁻¹ * y).val = y.val :=
      congrArg (fun z : SL(2, ℤ) => z.val) (mul_inv_cancel_left x y)
    have h0 := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℤ => z 0 0) he
    have h1 := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℤ => z 1 0) he
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    rw [← h0, ← h1]
    linear_combination -(x⁻¹ * y).val 1 0 * hd
  rw [h, Int.cast_sub, Int.cast_mul, Int.cast_mul]

theorem gamma0_ten_index : (Gamma0 10).index = 18 := by
  let f : Fin 18 → SL(2, ℤ) ⧸ Gamma0 10 := fun i => QuotientGroup.mk (index90Rep i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact index90Distinct i j ((index90Eq _ _).mp hij)
    · intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, hi⟩ := index90Cover (y.val 0 0) (y.val 1 0)
      exact ⟨i, (index90Eq _ _).mpr hi⟩
  change Nat.card (SL(2, ℤ) ⧸ Gamma0 10) = 18
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

end Q494
