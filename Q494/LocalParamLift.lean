import Q494.LocalParam

noncomputable section
namespace Q494.CurveValue
open Q494.Newton PowerSeries
variable {A D : Type*} [CommRing A] [CommRing D]

private abbrev ParamJet (D : Type*) [CommRing D] := TrivSqZeroExt D D

private def paramBase : ParamJet D →+* D where
  toFun z := z.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def paramTangent : ParamJet D →+ D where
  toFun z := z.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem paramProd (a b : ParamJet D) :
    paramTangent (a*b) = paramTangent a * paramBase b + paramBase a * paramTangent b := by
  change (a*b).snd = a.snd*b.fst + a.fst*b.snd
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
  ring

private def paramPair (a b : D) : ParamJet D := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

private theorem paramFst (a b : D) : paramBase (paramPair a b) = a := by
  change a + 0 = a
  exact add_zero _

private theorem paramSnd (a b : D) : paramTangent (paramPair a b) = b := by
  change 0 + b = b
  exact zero_add _

private def paramMap (q : A →+* D) (d : A →+ D)
    (rule : ∀ a b, d (a*b) = d a * q b + q a * d b) : A →+* ParamJet D where
  toFun a := paramPair (q a) (d a)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact (paramFst _ _).trans (map_zero q)
    · exact (paramSnd _ _).trans (map_zero d)
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact (paramFst _ _).trans (map_one q)
    · have h : d 1 = 0 := by simpa using (rule 1 1).symm
      exact (paramSnd _ _).trans h
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change paramBase (paramPair (q (a+b)) (d (a+b))) =
        paramBase (paramPair (q a) (d a) + paramPair (q b) (d b))
      simp only [map_add, paramFst]
    · change paramTangent (paramPair (q (a+b)) (d (a+b))) =
        paramTangent (paramPair (q a) (d a) + paramPair (q b) (d b))
      simp only [map_add, paramSnd]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change paramBase (paramPair (q (a*b)) (d (a*b))) =
        paramBase (paramPair (q a) (d a) * paramPair (q b) (d b))
      simp only [map_mul, paramFst]
    · change paramTangent (paramPair (q (a*b)) (d (a*b))) =
        paramTangent (paramPair (q a) (d a) * paramPair (q b) (d b))
      rw [paramProd, paramSnd, paramSnd, paramSnd, paramFst, paramFst, rule]

private theorem paramUnit (a : ParamJet D) (hu : IsUnit (paramBase a)) : IsUnit a := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  apply IsUnit.of_mul_eq_one (paramPair v (-paramTangent a * v^2))
  apply TrivSqZeroExt.ext
  · change paramBase (a * _) = 1
    rw [map_mul, paramFst, hv]
  · change paramTangent (a * _) = 0
    rw [paramProd, paramFst, paramSnd]
    linear_combination -paramTangent a * v * hv

private def paramDenoms (q : A →+* D) : Submonoid A where
  carrier := {a | IsUnit (q a)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change IsUnit (q (a*b))
    rw [map_mul]
    exact IsUnit.mul ha hb

set_option maxHeartbeats 1500000 in
theorem param_localize (q : A →+* D) (hi : Function.Injective q)
    (d : A →+ D) (rule : ∀ a b, d (a*b) = d a * q b + q a * d b)
    {x y : A} {U V Fx Fy : D} (hx : q x * U = 1) (hy : q y * V = 1)
    (hphi : phi U V = 0)
    (hfx : (d x)^2 = 1*(q x)^2*Fx^2*((1-16*q x)*(1+4*q x)))
    (hfy : (d y)^2 = 9*(q y)^2*Fy^2*((1-16*q y)*(1+4*q y))) :
    jacDen U V * Fx^2 = 9 * jacDen V U * Fy^2 := by
  let M := paramDenoms q
  let L := Localization M
  let i := algebraMap A L
  have hu (a : M) : IsUnit (q a.val) := a.property
  let ev : L →+* D := IsLocalization.lift hu
  have he (a : A) : ev (i a) = q a := IsLocalization.lift_eq _ _
  have hin : Function.Injective ev := by
    unfold ev
    rw [IsLocalization.lift_injective_iff]
    intro a b
    constructor
    · intro h
      exact (he a).symm.trans ((congrArg ev h).trans (he b))
    · intro h
      rw [hi h]
  have hj (a : M) : IsUnit (paramMap q d rule a.val) := by
    apply paramUnit
    change IsUnit (paramBase (paramPair (q a.val) (d a.val)))
    rw [paramFst]
    exact hu a
  let G : L →+* ParamJet D := IsLocalization.lift hj
  have hg (a : A) : G (i a) = paramPair (q a) (d a) := IsLocalization.lift_eq _ _
  have heq : paramBase.comp G = ev := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro a
    change paramBase (G (i a)) = ev (i a)
    rw [hg, paramFst, he]
  have hb (a : L) : paramBase (G a) = ev a := RingHom.congr_fun heq a
  let δ := paramTangent.comp G.toAddMonoidHom
  have hd (a : A) : δ (i a) = d a := by
    change paramTangent (G (i a)) = d a
    rw [hg, paramSnd]
  have hr (a b : L) : δ (a*b) = δ a * ev b + ev a * δ b := by
    change paramTangent (G (a*b)) = paramTangent (G a) * ev b + ev a * paramTangent (G b)
    rw [map_mul, paramProd, hb, hb]
  have huX : IsUnit (i x) := IsLocalization.map_units L
    (⟨x, IsUnit.of_mul_eq_one U hx⟩ : M)
  have huY : IsUnit (i y) := IsLocalization.map_units L
    (⟨y, IsUnit.of_mul_eq_one V hy⟩ : M)
  obtain ⟨X, hX⟩ := huX.exists_right_inv
  obtain ⟨Y, hY⟩ := huY.exists_right_inv
  have eX : ev X = U := by
    apply (IsUnit.of_mul_eq_one U hx).mul_left_cancel
    rw [hx, ← he x, ← map_mul, hX, map_one]
  have eY : ev Y = V := by
    apply (IsUnit.of_mul_eq_one V hy).mul_left_cancel
    rw [hy, ← he y, ← map_mul, hY, map_one]
  have hp : phi X Y = 0 := by
    apply hin
    rw [map_phi, eX, eY, hphi, map_zero]
  rw [← eX, ← eY]
  apply param_curve (ev := ev) δ hr hp hX hY
  · rw [hd, he]
    exact hfx
  · rw [hd, he]
    exact hfy

end Q494.CurveValue
