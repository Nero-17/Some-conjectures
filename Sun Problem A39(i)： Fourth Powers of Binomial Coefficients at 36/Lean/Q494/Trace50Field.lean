import Q494.SchwarzOrdinary
import Q494.SchwarzL

noncomputable section
namespace Q494.Trace50Field
open PowerSeries
open scoped nonZeroDivisors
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

abbrev P := Polynomial (PowerSeries ℂ)
abbrev L := FractionRing P
def i : P →+* L := algebraMap P L
def ι : PowerSeries ℂ →+* L := i.comp Polynomial.C
def l : L := i Polynomial.X

theorem inj : Function.Injective ι :=
  (IsFractionRing.injective P L).comp Polynomial.C_injective

private def D₀ : PowerSeries ℂ →+ L where
  toFun f := ι (derivative ℂ f)
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem D₀_mul (a b : PowerSeries ℂ) :
    D₀ (a*b) = D₀ a * ι b + ι a * D₀ b := by
  change ι (derivative ℂ (a*b)) = ι (derivative ℂ a) * ι b + ι a * ι (derivative ℂ b)
  rw [(derivative ℂ).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

private def jetCommRing (R : Type*) [CommRing R] : CommRing (ParamJet R) := inferInstance
local instance : CommRing (ParamJet L) := jetCommRing L

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

private def jet : P →+* ParamJet L :=
  Polynomial.eval₂RingHom (paramMap ι D₀ D₀_mul) (paramPair l (ι X)⁻¹)

private theorem jetC (f : PowerSeries ℂ) :
    jet (Polynomial.C f) = paramPair (ι f) (D₀ f) := by
  simp only [jet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

private theorem jetX : jet Polynomial.X = paramPair l (ι X)⁻¹ := by
  simp only [jet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem jet_base (a : P) : paramBase (jet a) = i a := by
  have h : paramBase.comp jet = i := by
    apply Polynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, jetC, paramFst]
      rfl
    · rw [RingHom.comp_apply, jetX, paramFst]
      rfl
  exact RingHom.congr_fun h a

private theorem jet_unit (a : P⁰) : IsUnit (jet (a.val : P) : ParamJet L) := by
  apply paramUnit
  rw [jet_base]
  exact IsLocalization.map_units L a

private def liftJet : L →+* ParamJet L := IsLocalization.lift jet_unit

private theorem lift_i (a : P) : liftJet (i a) = jet a :=
  IsLocalization.lift_eq _ _

private theorem lift_base (a : L) : paramBase (liftJet a) = a := by
  have h : paramBase.comp liftJet = RingHom.id L := by
    apply IsLocalization.ringHom_ext P⁰
    apply RingHom.ext
    intro b
    change paramBase (liftJet (i b)) = i b
    rw [lift_i, jet_base]
  exact RingHom.congr_fun h a

def d : L →+ L := paramTangent.comp liftJet.toAddMonoidHom

theorem mul (x y : L) : d (x*y) = d x*y+x*d y := by
  change paramTangent (liftJet (x*y)) = paramTangent (liftJet x)*y+x*paramTangent (liftJet y)
  rw [map_mul, paramProd, lift_base, lift_base]

theorem deriv (f : PowerSeries ℂ) : d (ι f) = ι (derivative ℂ f) := by
  change paramTangent (liftJet (i (Polynomial.C f))) = D₀ f
  rw [lift_i, jetC, paramSnd]

theorem compat (f : PowerSeries ℂ) : schwarzTheta d (ι X) (ι f) = ι (schwarzEuler f) := by
  change ι X * d (ι f) = ι (X * derivative ℂ f)
  rw [deriv, map_mul]

theorem hl : ι X * d l = 1 := by
  have h : ι X ≠ 0 := fun e => PowerSeries.X_ne_zero (inj (e.trans (map_zero ι).symm))
  change ι X * paramTangent (liftJet (i Polynomial.X)) = 1
  rw [lift_i, jetX, paramSnd, mul_inv_cancel₀ h]

theorem quotient (a b : L) (hb : b ≠ 0) :
    d (a / b) = (d a * b - a * d b) / b ^ 2 := by
  have h := mul (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  apply (eq_div_iff (pow_ne_zero 2 hb)).2
  rw [h]
  field_simp
  <;> ring

theorem ht : d (ι X) = 1 := by
  rw [deriv, derivative_X, map_one]

end Q494.Trace50Field
