import Q494.PhiLocal
import Q494.T2CurveValue

noncomputable section
namespace Q494.PhiEisenstein
open Polynomial Q494.CurveValue

variable {S K : Type*} [CommRing S] [CommRing K] {ev : S →+* K} {x y : S}

private theorem rat_zero : RationalAt ev x y 0 := by
  simpa only [sub_self] using (RationalAt.sub (ev := ev) (X := x) (Y := y) .one .one)

private theorem rat_add {a b : S} (ha : RationalAt ev x y a) (hb : RationalAt ev x y b) :
    RationalAt ev x y (a+b) := by
  simpa only [zero_sub, sub_neg_eq_add] using ha.sub (rat_zero.sub hb)

private theorem rat_pow {a : S} (ha : RationalAt ev x y a) (n : ℕ) :
    RationalAt ev x y (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

private theorem rat_poly {R : Type*} [CommRing R] (F : R[X] →+* S)
    (hx : RationalAt ev x y (F X)) (hc : ∀ a, RationalAt ev x y (F (C a))) (P : R[X]) :
    RationalAt ev x y (F P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add]; exact rat_add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (hc a).mul (rat_pow hx n)

theorem local_rational (p : ℕ) [Fact p.Prime] (a : LocalCurve p) :
    RationalAt (diagonalLocal p) (localX p) (localY p) a := by
  let F := algebraMap (Curve p) (LocalCurve p)
  let G := F.comp (Ideal.Quotient.mk (Ideal.span {integralPhi p}))
  have hc (b : Curve p) : RationalAt (diagonalLocal p) (localX p) (localY p) (F b) := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine rat_poly G .y (fun Q => ?_) P
    refine rat_poly (G.comp C) .x (fun z => ?_) Q
    rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
    generalize z.val = n
    induction n with
    | zero => rw [Nat.cast_zero]; exact rat_zero
    | succ n ih => rw [Nat.cast_succ]; exact rat_add ih .one
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.surj (denoms p) a
  refine RationalAt.quotient (hc b) (hc c) ?_ ?_
  · change IsUnit (diagonalLocal p (algebraMap (Curve p) (LocalCurve p) c))
    rw [diagonalLocal, IsLocalization.lift_eq]
    exact c.property
  · rw [mul_comm]
    exact hbc

end Q494.PhiEisenstein
