import Q494.Puiseux67Roots
import Q494.Puiseux67Factor

open Polynomial Q494.PhiEisenstein
noncomputable section
namespace Q494.Puiseux67

variable {k : Type*} [Field k]

theorem phi_degree (a : k) : (Newton.phi (C a) X).natDegree = 4 := by
  rw [Newton.phi_quartic]
  unfold Newton.quartic

  have he : Newton.cubicCoeff (C a) = C (Newton.cubicCoeff a) := by simp [Newton.cubicCoeff, map_ofNat]
  have hf : Newton.quadraticCoeff (C a) = C (Newton.quadraticCoeff a) := by simp [Newton.quadraticCoeff, map_ofNat]
  have hg : Newton.linearCoeff (C a) = C (Newton.linearCoeff a) := by simp [Newton.linearCoeff, map_ofNat]
  have hh : (C a - 12)^4 = C ((a-12)^4) := by simp [map_ofNat]
  rw [he, hf, hg, hh]
  compute_degree!

set_option maxHeartbeats 1000000 in
theorem local_cubic (x : LaurentSeries k) (hx : x.coeff (-1) = 1)
    (hbelow : ∀ n : ℤ, n < -1 → x.coeff n = 0)
    (hphi : Newton.phi x (laurentExpand 3 (by decide) x) = 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ Q : (LaurentSeries k)[X], Newton.phi (C x) X =
      (X - C (laurentExpand 3 (by decide) x)) * Q ∧ Q.natDegree = 3 ∧ Irreducible Q := by
  let P : (LaurentSeries k)[X] := Newton.phi (C x) X
  let i : LaurentSeries k →+* LaurentSeries k := laurentExpand 3 (by decide)
  let b : Fin 3 → LaurentSeries k := fun j => branch x (ζ ^ j.val)
  have d : P.natDegree = 4 := by
    exact phi_degree x
  have ha : P.IsRoot (i x) := by
    change evalRingHom (i x) (Newton.phi (C x) X) = 0
    rw [Newton.map_phi]
    simpa [i] using hphi
  have hb (j : Fin 3) : (P.map i).IsRoot (b j) := by
    rw [IsRoot, eval_map]
    change eval₂RingHom i (b j) (Newton.phi (C x) X) = 0
    rw [Newton.map_phi]
    change Newton.phi (eval₂ i (b j) (C x)) (eval₂ i (b j) X) = 0
    rw [eval₂_C, eval₂_X]
    exact branch_phi x hx hbelow hphi hζ j
  have hout (u : LaurentSeries k) (j : Fin 3) : i u ≠ b j := by
    intro he
    have hh := congrArg (fun s : LaurentSeries k => s.coeff (-1)) he
    change (laurentExpand 3 (by decide) u).coeff (-1) = (branch x (ζ^j.val)).coeff (-1) at hh
    rw [expand_coeff_zero 3 (by decide) u (by norm_num), branch_negative _ _ _ (by decide),
      if_pos rfl] at hh
    exact inv_ne_zero (pow_ne_zero j.val (hζ.ne_zero (by decide))) hh.symm
  have hinj : Function.Injective b := branches_distinct x hζ
  exact cubicFactor i P d (i x) ha (b 0) (b 1) (b 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (fun u => ⟨hout u 0, hout u 1, hout u 2⟩) (hb 0) (hb 1) (hb 2)

end Q494.Puiseux67


