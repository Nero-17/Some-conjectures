import Q494.PhiLocalRational

noncomputable section
namespace Q494.PhiEisenstein
open Q494.Newton Q494.CurveValue Polynomial

variable {S : Type*} [CommRing S]

private abbrev Jet (S : Type*) [CommRing S] := TrivSqZeroExt S S

private def base : Jet S →+* S where
  toFun z := z.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def tangent : Jet S →+ S where
  toFun z := z.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem tangent_mul (a b : Jet S) :
    tangent (a*b) = tangent a * base b + base a * tangent b := by
  change (a*b).snd = a.snd*b.fst + a.fst*b.snd
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
  ring

private def jet (a b : S) : Jet S := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

private theorem jet_base (a b : S) : base (jet a b) = a := by
  change a + 0 = a
  exact add_zero _

private theorem jet_tangent (a b : S) : tangent (jet a b) = b := by
  change 0 + b = b
  exact zero_add _

private theorem jet_relation (x y v : S) (hr : phi x y = 0) (hv : phiY x y * v = 1) :
    phi (jet x (-x)) (jet y (x * phiY y x * v)) = 0 := by
  apply TrivSqZeroExt.ext
  · change base (phi _ _) = 0
    rw [map_phi, jet_base, jet_base, hr]
  · change tangent (phi _ _) = 0
    rw [derivative_phi (K := S) (S := Jet S) (base (S := S)) (tangent (S := S))
      (tangent_mul (S := S)), jet_base, jet_base, jet_tangent, jet_tangent]
    linear_combination x * phiY y x * hv

variable {p : ℕ} [Fact p.Prime]

private theorem jet_map_phiY {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (a b : R) : f (phiY a b) = phiY (f a) (f b) := by
  simp only [phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

theorem local_phiY_unit (hp : IsUnit (40320000 : ZMod (p^2))) :
    IsUnit (phiY (localX p) (localY p)) := by
  rw [localX, localY, ← jet_map_phiY]
  apply local_unit_of_diagonal
  rw [jet_map_phiY, diagonal_X, diagonal_Y]
  have h : phiY (36 : ZMod (p^2)) 36 = -40320000 := by
    unfold phiY Newton.slope cubicCoeff quadraticCoeff linearCoeff
    ring
  rw [h]
  exact hp.neg

theorem local_phiY_unit_of_prime (hp : 7 < p) :
    IsUnit (phiY (localX p) (localY p)) := by
  apply local_phiY_unit
  have hc (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 7) : Nat.Coprime n (p^2) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt h1 (lt_of_le_of_lt h2 hp))).symm.pow_right 2
  have hu (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 7) : IsUnit (n : ZMod (p^2)) :=
    (ZMod.unitOfCoprime n (hc n h1 h2)).isUnit
  have hprod := ((((hu 2 (by decide) (by decide)).pow 10).mul
    ((hu 3 (by decide) (by decide)).pow 2)).mul
    ((hu 5 (by decide) (by decide)).pow 4)).mul (hu 7 (by decide) (by decide))
  convert hprod using 1
  ring

private theorem curve_ext {f g : Curve p →+* S}
    (hx : f (curveX p) = g (curveX p)) (hy : f (curveY p) = g (curveY p)) : f = g := by
  let q := Ideal.Quotient.mk (Ideal.span {integralPhi p})
  have H : f.comp q = g.comp q := by
    apply Polynomial.ringHom_ext _ hy
    have H' : (f.comp q).comp C = (g.comp q).comp C := by
      apply Polynomial.ringHom_ext _ hx
      intro a
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
    exact fun a => RingHom.congr_fun H' a
  apply RingHom.ext
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun H P

set_option maxHeartbeats 800000 in
private theorem exists_curve_jet (e : Curve p →+* S) (A B : Jet S) (hr : phi A B = 0)
    (hx : base A = e (curveX p)) (hy : base B = e (curveY p)) :
    ∃ F : Curve p →+* Jet S, F (curveX p) = A ∧ F (curveY p) = B ∧
      base.comp F = e := by
  let i := e.comp
    ((Ideal.Quotient.mk (Ideal.span {integralPhi p})).comp
      ((C : (ZMod (p^2))[X] →+* (ZMod (p^2))[X][X]).comp C))
  let f := cuspEval ((TrivSqZeroExt.inlHom S S).comp i) A B
  have hA : f (C X) = A := by simp only [f, cuspEval, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hB : f X = B := by simp only [f, cuspEval, coe_eval₂RingHom, eval₂_X]
  have hz : ∀ P ∈ Ideal.span {integralPhi p}, f P = 0 := by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, integralPhi, map_phi, hA, hB, hr, zero_mul]
  let F := Ideal.Quotient.lift _ f hz
  have hX : F (curveX p) = A := hA
  have hY : F (curveY p) = B := hB
  refine ⟨F, hX, hY, curve_ext ?_ ?_⟩
  · rw [RingHom.comp_apply, hX, hx]
  · rw [RingHom.comp_apply, hY, hy]

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

local instance (priority := high) localCurveAdd (n : ℕ) : AddMonoid (LocalCurve n) :=
  (inferInstance : CommRing (LocalCurve n)).toAddMonoid

private theorem theta_along (e : LocalCurve p →+* S)
    (hu : IsUnit (phiY (e (localX p)) (e (localY p)))) :
    ∃ d : LocalCurve p →+ S,
      (∀ a b, d (a*b) = d a * e b + e a * d b) ∧ d (localX p) = -e (localX p) ∧
      phiY (e (localX p)) (e (localY p)) * d (localY p) =
        e (localX p) * phiY (e (localY p)) (e (localX p)) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hr : phi (e (localX p)) (e (localY p)) = 0 := by
    rw [← map_phi, local_relation, map_zero]
  obtain ⟨F, hX, hY, hF⟩ := exists_curve_jet
    (e.comp (algebraMap (Curve p) (LocalCurve p))) _ _
    (jet_relation _ _ v hr hv) (jet_base _ _) (jet_base _ _)
  have hf (a : Curve p) : base (F a) = e (algebraMap (Curve p) (LocalCurve p) a) :=
    RingHom.congr_fun hF a
  have huF (a : denoms p) : IsUnit (F a) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (base (F a))
    rw [hf]
    exact (IsLocalization.map_units (LocalCurve p) a).map e
  let G : LocalCurve p →+* Jet S := IsLocalization.lift huF
  have hG : base.comp G = e := by
    apply IsLocalization.ringHom_ext (denoms p)
    apply RingHom.ext
    intro a
    change base (IsLocalization.lift huF (algebraMap (Curve p) (LocalCurve p) a)) = _
    rw [IsLocalization.lift_eq, hf, RingHom.comp_apply]
  have hbase (a : LocalCurve p) : base (G a) = e a := RingHom.congr_fun hG a
  refine ⟨tangent.comp G.toAddMonoidHom, ?_, ?_, ?_⟩
  · intro a b
    change tangent (G (a*b)) = tangent (G a) * e b + e a * tangent (G b)
    rw [map_mul, tangent_mul, hbase, hbase]
  · change tangent (G (localX p)) = _
    have hx' : G (localX p) = F (curveX p) := IsLocalization.lift_eq _ _
    rw [hx', hX, jet_tangent]
  · change phiY _ _ * tangent (G (localY p)) = _
    have hy' : G (localY p) = F (curveY p) := IsLocalization.lift_eq _ _
    rw [hy', hY, jet_tangent]
    linear_combination e (localX p) * phiY (e (localY p)) (e (localX p)) * hv

theorem local_theta (hu : IsUnit (phiY (localX p) (localY p))) :
    ∃ d : LocalCurve p →+ LocalCurve p,
      (∀ a b, d (a*b) = d a * b + a * d b) ∧ d (localX p) = -localX p ∧
      phiY (localX p) (localY p) * d (localY p) = localX p * phiY (localY p) (localX p) :=
  theta_along (RingHom.id (LocalCurve p)) hu

end Q494.PhiEisenstein
