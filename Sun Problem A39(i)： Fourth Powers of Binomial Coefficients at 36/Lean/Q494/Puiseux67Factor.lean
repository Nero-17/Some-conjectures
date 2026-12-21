import Mathlib

open Polynomial
namespace Q494.Puiseux67

variable {K L E : Type*} [Field K] [Field L] [Field E]

theorem cubicFactor (i : L →+* E) (P : L[X]) (d : P.natDegree = 4)
    (a : L) (ha : P.IsRoot a) (b c e : E)
    (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e)
    (outside : ∀ x, i x ≠ b ∧ i x ≠ c ∧ i x ≠ e)
    (hb : (P.map i).IsRoot b) (hc : (P.map i).IsRoot c)
    (he : (P.map i).IsRoot e) :
    ∃ Q : L[X], P = (X - C a) * Q ∧ Q.natDegree = 3 ∧ Irreducible Q := by
  classical
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ha
  have nq : Q ≠ 0 := by
    intro h
    simp [hQ, h] at d
  rw [hQ, natDegree_mul (X_sub_C_ne_zero a) nq, natDegree_X_sub_C] at d
  have dq : Q.natDegree = 3 := by omega
  refine ⟨Q, hQ, dq, ?_⟩
  have liftRoot : ∀ z : E, i a ≠ z → (P.map i).IsRoot z → (Q.map i).IsRoot z := by
    intro z hz h
    simp only [IsRoot, hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hz))
  have dm : (Q.map i).natDegree = 3 := by rw [natDegree_map, dq]
  have nm : Q.map i ≠ 0 := by intro h; simp [h] at dm
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have rx := (mem_roots nq).mp hx
  have mx : (Q.map i).IsRoot (i x) := by
    unfold IsRoot at rx ⊢
    rw [eval_map, eval₂_at_apply, rx, map_zero]
  have bound : ({i x, b, c, e} : Finset E).card ≤ (Q.map i).natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    rw [mem_roots nm]
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> subst z
    · exact mx
    · exact liftRoot _ (outside a).1 hb
    · exact liftRoot _ (outside a).2.1 hc
    · exact liftRoot _ (outside a).2.2 he
  obtain ⟨xb, xc, xe⟩ := outside x
  simp [dm, xb, xc, xe, bc, be, ce] at bound

theorem linearFactor (j : K →+* L) (P A B : K[X]) (Q : L[X])
    (d : P.natDegree = 4) (h : P = A * B)
    (da : 0 < A.natDegree) (db : 0 < B.natDegree)
    (dq : Q.natDegree = 3) (irr : Irreducible Q) (dvd : Q ∣ P.map j) :
    A.natDegree = 1 ∨ B.natDegree = 1 := by
  have na : A ≠ 0 := by intro hz; simp [hz] at da
  have nb : B ≠ 0 := by intro hz; simp [hz] at db
  rw [h, natDegree_mul na nb] at d
  rw [h, Polynomial.map_mul] at dvd
  rcases irr.prime.dvd_or_dvd dvd with u | u
  · have v := natDegree_le_of_dvd u (show A.map j ≠ 0 by
      intro hz
      have w := natDegree_map (p := A) j
      rw [hz, natDegree_zero] at w
      omega)
    rw [natDegree_map] at v
    omega
  · have v := natDegree_le_of_dvd u (show B.map j ≠ 0 by
      intro hz
      have w := natDegree_map (p := B) j
      rw [hz, natDegree_zero] at w
      omega)
    rw [natDegree_map] at v
    omega

end Q494.Puiseux67

